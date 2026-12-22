//! SHAKE256 from OpenSSL's libcrypto, the optimized reference (on Apple
//! silicon it uses the ARMv8 SHA-3 instructions).
use std::ffi::{c_char, c_int, c_void};

unsafe extern "C" {
    fn EVP_MD_fetch(ctx: *mut c_void, name: *const c_char, props: *const c_char) -> *mut c_void;
    fn EVP_MD_CTX_new() -> *mut c_void;
    fn EVP_DigestInit_ex(ctx: *mut c_void, md: *const c_void, engine: *mut c_void) -> c_int;
    fn EVP_DigestUpdate(ctx: *mut c_void, d: *const c_void, n: usize) -> c_int;
    fn EVP_DigestFinalXOF(ctx: *mut c_void, out: *mut u8, n: usize) -> c_int;
    fn OpenSSL_version(t: c_int) -> *const c_char;
}

pub struct Shake256 {
    md: *mut c_void,
    ctx: *mut c_void,
}

impl Shake256 {
    pub fn new() -> Self {
        unsafe {
            let md = EVP_MD_fetch(std::ptr::null_mut(), c"SHAKE256".as_ptr(), std::ptr::null());
            assert!(!md.is_null());
            let ctx = EVP_MD_CTX_new();
            assert!(!ctx.is_null());
            Shake256 { md, ctx }
        }
    }
    pub fn xof(&mut self, msg: &[u8], out: &mut [u8]) {
        unsafe {
            assert_eq!(EVP_DigestInit_ex(self.ctx, self.md, std::ptr::null_mut()), 1);
            assert_eq!(EVP_DigestUpdate(self.ctx, msg.as_ptr().cast(), msg.len()), 1);
            assert_eq!(EVP_DigestFinalXOF(self.ctx, out.as_mut_ptr(), out.len()), 1);
        }
    }
}

pub fn version() -> String {
    unsafe { std::ffi::CStr::from_ptr(OpenSSL_version(0)).to_string_lossy().into_owned() }
}
