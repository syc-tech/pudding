/-! SHA-256 (FIPS 180-4), written so that the compiler can keep every word in a register. Tests compare it
with published results, a separate Lean implementation and Python. Nothing is proved about it, and no
proof depends on how it works. -/

namespace PuddingDB.Sha256

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def constants : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Do the rounds that are left. `w0` to `w15` are the next 16 words of the message schedule. -/
private def rounds (left : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
    (a b c d e f g h : UInt32) : State :=
  match left with
  | 0 => ⟨a, b, c, d, e, f, g, h⟩
  | left + 1 =>
    let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      constants.getD (63 - left) 0 + w0
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    let next := w0 + (rotr w1 7 ^^^ rotr w1 18 ^^^ (w1 >>> 3)) + w9 + (rotr w14 17 ^^^ rotr w14 19 ^^^ (w14 >>> 10))
    rounds left w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 next (t1 + t2) a b c (d + t1) e f g

@[inline] private def word (bytes : ByteArray) (i : Nat) : UInt32 :=
  ((bytes.get! i).toUInt32 <<< 24) ||| ((bytes.get! (i + 1)).toUInt32 <<< 16) |||
    ((bytes.get! (i + 2)).toUInt32 <<< 8) ||| (bytes.get! (i + 3)).toUInt32

private def blocks (bytes : ByteArray) : Nat → Nat → State → State
  | 0, _, s => s
  | n + 1, i, s =>
    let w := fun (k : Nat) => word bytes (i + 4 * k)
    let t := rounds 64 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12)
      (w 13) (w 14) (w 15) s.a s.b s.c s.d s.e s.f s.g s.h
    blocks bytes n (i + 64)
      ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

private def zeros : ByteArray := ⟨Array.replicate 64 0⟩

@[inline] private def putWord (out : ByteArray) (w : UInt32) : ByteArray :=
  (((out.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

/-- Add a 1 bit, then zeros, then the length in bits as 8 bytes, to fill a whole number of blocks. -/
private def pad (message : ByteArray) : ByteArray :=
  let bits := message.size.toUInt64 * 8
  let filled := message.push 0x80 ++ zeros.extract 0 ((119 - message.size % 64) % 64)
  putWord (putWord filled (bits >>> 32).toUInt32) bits.toUInt32

/-- The definition of SHA-256. -/
def compute (message : ByteArray) : ByteArray :=
  let padded := pad message
  let s := blocks padded (padded.size / 64) 0 initial
  putWord (putWord (putWord (putWord (putWord (putWord (putWord (putWord (.emptyWithCapacity 32)
    s.a) s.b) s.c) s.d) s.e) s.f) s.g) s.h

private opaque sealed : { f : ByteArray → ByteArray // f = compute } := ⟨compute, rfl⟩

/-- This is `compute`, but Lean cannot unfold it. Without this, checking a proof that mentions a hash could
run SHA-256, which is very slow. -/
def hash (message : ByteArray) : ByteArray := sealed.1 message

theorem hash_eq (message : ByteArray) : hash message = compute message := congrFun sealed.2 message

end PuddingDB.Sha256
