//! Separate public Ring-SIS research fixture and timing harness.
//! Parameters are illustrations only; this is not a secure profile,
//! a production hash, or a security estimator.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;

use std::time::Instant;

// Exact for canonical operands; Lean proves this fold for t=2^b,
// t+1 modulus and products <= t*t in Research/FermatReduction.lean.
#[inline(always)]
fn mul(a: u64, b: u64, q: u64) -> u64 {
    let x = a*b;
    let y = match q {
        257 => (x & 255) + 257 - (x >> 8),
        65537 => (x & 65535) + 65537 - (x >> 16),
        _ => return x % q,
    };
    if y >= q { y-q } else { y }
}
#[inline(always)]
fn add(a: u64, b: u64, q: u64) -> u64 {
    let y=a+b;
    if y>=q {y-q} else {y}
}
#[inline(always)]
fn sub(a: u64, b: u64, q: u64) -> u64 {
    if a>=b {a-b} else {a+q-b}
}
fn check_modular_arithmetic() {
    for a in 0..257 { for b in 0..257 { assert_eq!(mul(a,b,257),a*b%257); } }
    let mut seed=0x12345678abcdef01u64;
    for _ in 0..100000 {
        seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17;
        let a=seed%65537;
        let b=(seed>>16)%65537;
        assert_eq!(mul(a,b,65537),a*b%65537);
    }
    for a in [0,1,65535,65536] {
        for b in [0,1,65535,65536] {
            assert_eq!(mul(a,b,65537),a*b%65537);
        }
    }
}
fn pow(mut a: u64, mut n: u64, q: u64) -> u64 {
    let mut r = 1;
    while n != 0 {
        if n & 1 != 0 { r = mul(r, a, q); }
        a = mul(a, a, q);
        n >>= 1;
    }
    r
}

fn ntt(x: &mut [u64], omega: u64, q: u64) {
    let n = x.len();
    assert!(n.is_power_of_two());
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - n.trailing_zeros());
        if i < j { x.swap(i, j); }
    }
    let mut len = 2;
    while len <= n {
        let step = pow(omega, (n / len) as u64, q);
        for block in x.chunks_exact_mut(len) {
            let mut t = 1;
            for j in 0..len/2 {
                let a = block[j];
                let b = mul(block[j+len/2], t, q);
                block[j] = add(a,b,q);
                block[j+len/2] = sub(a,b,q);
                t = mul(t,step,q);
            }
        }
        len *= 2;
    }
}

struct Params {
    n: usize,
    k: usize,
    q: u64,
    w: usize,
    psi: u64,
    omega: u64,
    key: Vec<Vec<u64>>,
    key_ntt: Vec<Vec<u64>>,
    twist: Vec<u64>,
    inv_twist: Vec<u64>,
}
impl Params {
    fn new(n: usize, k: usize, q: u64, generator: u64, toy: bool) -> Self {
        assert!(n.is_power_of_two() && (k*1024)%n == 0);
        assert_eq!((q-1)%(2*n) as u64, 0);
        let w = (64-(q-1).leading_zeros()) as usize;
        assert!(1+2*n*w <= k*1024);
        let psi = pow(generator,(q-1)/(2*n) as u64,q);
        assert_eq!(pow(psi,n as u64,q),q-1);
        assert_eq!(pow(psi,2*n as u64,q),1);
        let omega = mul(psi,psi,q);
        let twist = (0..n).map(|i| pow(psi,i as u64,q)).collect::<Vec<_>>();
        let ip = pow(psi,q-2,q);
        let inv_twist = (0..n).map(|i| pow(ip,i as u64,q)).collect::<Vec<_>>();
        let mut seed = 0x5048534953464958u64;
        let key = (0..k*1024/n).map(|i| {
            (0..n).map(|j| {
                if toy { ((17+29*i+13*j+j*j) as u64)%q }
                else { // Reproducible synthetic benchmark data, not uniform key generation.
                    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
                    seed % q
                }
            }).collect::<Vec<_>>()
        }).collect::<Vec<_>>();
        let key_ntt = key.iter().map(|a| {
            let mut x = a.iter().zip(&twist).map(|(&v,&t)| mul(v,t,q)).collect::<Vec<_>>();
            ntt(&mut x,omega,q);
            x
        }).collect();
        Self {n,k,q,w,psi,omega,key,key_ntt,twist,inv_twist}
    }
    fn preprocess(&self, bits: &[bool], use_ph: bool) -> Vec<u64> {
        assert_eq!(bits.len(), self.k*1024);
        if !use_ph {
            return bits.iter().map(|&b| u64::from(b)).collect();
        }
        let mut result = Vec::with_capacity(bits.len());
        for chunk in bits.chunks_exact(1024) {
            let mut state = [0u64;16];
            for (j,&bit) in chunk.iter().enumerate() {
                if bit { state[j/64] |= 1 << (j%64); }
            }
            ph256::permute(&mut state);
            result.extend((0..1024).map(|j| (state[j/64]>>(j%64))&1));
        }
        result
    }
    fn direct(&self, x: &[u64]) -> Vec<u64> {
        let mut y = vec![0; self.n];
        for (a,b) in self.key.iter().zip(x.chunks_exact(self.n)) {
            for (i,&v) in b.iter().enumerate() {
                if v == 0 { continue; }
                for (j,&c) in a.iter().enumerate() {
                    let s = i+j;
                    if s < self.n { y[s] = (y[s]+mul(c,v,self.q))%self.q; }
                    else { y[s-self.n] = (y[s-self.n]+self.q-mul(c,v,self.q))%self.q; }
                }
            }
        }
        y
    }
    fn fast(&self,x:&[u64]) -> Vec<u64> {
        let mut sum = vec![0;self.n];
        for (a,b) in self.key_ntt.iter().zip(x.chunks_exact(self.n)) {
            let mut v = b.iter().zip(&self.twist).map(|(&x,&t)| mul(x,t,self.q)).collect::<Vec<_>>();
            ntt(&mut v,self.omega,self.q);
            for (s,(&a,&b)) in sum.iter_mut().zip(a.iter().zip(&v)) {
                *s = add(*s,mul(a,b,self.q),self.q);
            }
        }
        ntt(&mut sum,pow(self.omega,self.q-2,self.q),self.q);
        let inv_n = pow(self.n as u64,self.q-2,self.q);
        for (s,&t) in sum.iter_mut().zip(&self.inv_twist) {
            *s = mul(mul(*s,inv_n,self.q),t,self.q);
        }
        sum
    }
    fn compress(&self, bits: &[bool], use_ph: bool, check: bool) -> Vec<u64> {
        let x = self.preprocess(bits,use_ph);
        let y = self.fast(&x);
        if check { assert_eq!(y,self.direct(&x)); }
        y
    }
    fn leaf(&self, x: Option<&[u8]>, use_ph: bool, check: bool) -> Vec<u64> {
        let mut bits = vec![false;self.k*1024];
        if let Some(x) = x {
            bits[1] = true;
            for (i,&b) in x.iter().enumerate() {
                for j in 0..8 { bits[2+8*i+j] = (b>>j)&1 != 0; }
            }
        }
        self.compress(&bits,use_ph,check)
    }
    fn branch(&self, l:&[u64],r:&[u64],use_ph:bool,check:bool) -> Vec<u64> {
        let mut bits=vec![false;self.k*1024];
        bits[0]=true;
        for (i,&v) in l.iter().chain(r).enumerate() {
            for j in 0..self.w { bits[1+i*self.w+j]=(v>>j)&1!=0; }
        }
        self.compress(&bits,use_ph,check)
    }
    fn tree(&self,chunks:&[&[u8]],use_ph:bool,check:bool)->Vec<u64> {
        match chunks {
            []=>self.leaf(None,use_ph,check),
            [a]=>self.leaf(Some(a),use_ph,check),
            _=>{
                let (a,b)=chunks.split_at(chunks.len()/2);
                self.branch(&self.tree(a,use_ph,check),&self.tree(b,use_ph,check),use_ph,check)
            }
        }
    }
    fn hash(&self,m:&[u8],use_ph:bool,check:bool)->Vec<u64> {
        let rate=(self.k*1024-2)/8;
        let mut pad=m.to_vec();
        let count=rate-m.len()%rate;
        if count==1 {pad.push(0x9f)}
        else {pad.push(0x1f);pad.resize(pad.len()+count-2,0);pad.push(0x80)}
        let chunks=pad.chunks_exact(rate).collect::<Vec<_>>();
        self.tree(&chunks,use_ph,check)
    }
}

fn main() {
    check_modular_arithmetic();
    if std::env::args().nth(1).as_deref() == Some("--timing") {
        use std::hint::black_box;
        for (n,k,q,g) in [(64,2,257,3),(256,9,65537,3),(512,18,65537,3)] {
            let p=Params::new(n,k,q,g,false);
            let message=(0..131072).map(|i| (i*251+7) as u8).collect::<Vec<_>>();
            let bits=(0..k*1024).map(|i| (i%3)==1).collect::<Vec<_>>();
            for ph in [false,true] {
                assert_eq!(p.fast(&p.preprocess(&bits,ph)),p.direct(&p.preprocess(&bits,ph)));
                let start=Instant::now();
                for _ in 0..5 { black_box(p.hash(&message,ph,false)); }
                println!("n={n} k={k} q={q} PH={ph} wire_key_bits={} digest_bits={} hash_MiB_s={:.3} root_order={}",
                    k*1024*p.w,n*p.w,(5*message.len()) as f64/(1<<20) as f64/start.elapsed().as_secs_f64(),p.psi);
            }
        }
    } else {
        let p=Params::new(8,1,257,3,true);
        for n in [0,1,126,127,128,255,256,513] {
            let m=(0..n).map(|i| (i*251+7) as u8).collect::<Vec<_>>();
            println!("{n} {}",p.hash(&m,true,true).iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        }
    }
}
