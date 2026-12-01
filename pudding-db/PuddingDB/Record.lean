import PuddingDB.Store
import PuddingDB.Fallback

/-! The bytes of each record, with a proof that decoding gives back exactly what was encoded. -/

namespace PuddingDB.Log
open Merkle

inductive Record where
  | atom (atom : Atom)
  | full (hash : Hash) (edges : List Edge)
  | fallback (hash : Hash) (depth older : Nat) (delta : Fallback.Delta Edge)
  deriving Inhabited

/-! ### Encoding -/

def putNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then out.push n.toUInt8 else putNat (out.push (n % 128 + 128).toUInt8) (n / 128)

def putAtom (out : ByteArray) (a : Atom) : ByteArray := out.push a.kind.toByte ++ a.text.toUTF8

def putLink (self : Nat) (out : ByteArray) : Link → ByteArray
  | .at offset => putNat out ((self - offset) * 2)
  | .atom a => putAtom (putNat out (a.text.utf8ByteSize * 2 + 1)) a

def putEdge (self : Nat) (out : ByteArray) (e : Edge) : ByteArray :=
  putLink self (putLink self out e.1) e.2

def putMany (put : ByteArray → α → ByteArray) (out : ByteArray) (xs : List α) : ByteArray :=
  xs.foldl put (putNat out xs.length)

def Record.encode (self : Nat) : Record → ByteArray
  | .atom a => putAtom (putNat (ByteArray.empty.push 1) a.text.utf8ByteSize) a
  | .full h edges => putMany (putEdge self) (putHash (ByteArray.empty.push 2) h) edges
  | .fallback h depth older d =>
    let out := putNat (putNat (putHash (ByteArray.empty.push 3) h) depth) (self - older)
    putMany (fun out (i, e) => putEdge self (putNat out i) e) (putMany putNat out d.removed) d.added

/-! ### Decoding -/

/-- Reading fails if the bytes end early. The caller then supplies more. -/
abbrev Parser := ReaderT ByteArray (StateT Nat Option)

/-- Skip some bytes, and return where they start. -/
def take (size : Nat) : Parser Nat := fun bytes start =>
  if start + size ≤ bytes.size then some (start, start + size) else none

@[inline] def getByte : Parser UInt8 := fun bytes start =>
  if h : start < bytes.size then some (bytes[start], start + 1) else none

def getNat (scale value : Nat := 0) : Parser Nat := fun bytes start =>
  if h : start < bytes.size then
    let b := bytes[start]
    let value := value + ((b.toNat % 128) <<< scale)
    if b < 128 then some (value, start + 1) else getNat (scale + 7) value bytes (start + 1)
  else none
termination_by bytes start => bytes.size - start

@[inline] def getText (size : Nat) : Parser String := fun bytes start =>
  if start + size ≤ bytes.size then
    (String.fromUTF8? (bytes.extract start (start + size))).map (·, start + size)
  else none

@[inline] def getAtom (size : Nat) : Parser Atom := do
  let some kind := Kind.ofByte? (← getByte) | failure
  return ⟨kind, ← getText size⟩

def getDigest : Parser Hash := fun bytes start =>
  if start + 32 ≤ bytes.size then some (getHash bytes start, start + 32) else none

/-- Links only point backwards, so following them always ends. -/
@[inline] def getBack (self : Nat) (distance : Nat) : Parser Nat :=
  if 0 < distance ∧ distance ≤ self then pure (self - distance) else failure

@[inline] def getLink (self : Nat) : Parser Link := do
  let n ← getNat
  if n % 2 = 1 then return .atom (← getAtom (n / 2)) else return .at (← getBack self (n / 2))

@[inline] def getEdge (self : Nat) : Parser Edge := do return (← getLink self, ← getLink self)

@[specialize] def getTimes (get : Parser α) : Nat → List α → Parser (List α)
  | 0, found => return found.reverse
  | n + 1, found => do getTimes get n ((← get) :: found)

@[specialize] def getMany (get : Parser α) : Parser (List α) := do getTimes get (← getNat) []

def Record.decode (self : Nat) : Parser Record := do
  match ← getByte with
  | 1 => return .atom (← getAtom (← getNat))
  | 2 => return .full (← getDigest) (← getMany (getEdge self))
  | 3 =>
    let h ← getDigest
    let depth ← getNat
    let older ← getBack self (← getNat)
    let removed ← getMany getNat
    return .fallback h depth older ⟨removed, ← getMany do return (← getNat, ← getEdge self)⟩
  | _ => failure

/-! ### Decoding what was encoded

`Parses p bytes a` means that `p` reads exactly these bytes and returns `a`, whatever is around them. -/

def Parses (p : Parser α) (bytes : ByteArray) (a : α) : Prop :=
  ∀ before after, p (before ++ bytes ++ after) before.size = some (a, before.size + bytes.size)

theorem Parses.pure (a : α) : Parses (Pure.pure a) .empty a := fun _ _ => by
  simp only [ByteArray.size_empty, Nat.add_zero]; rfl

theorem Parses.bind {p : Parser α} {f : α → Parser β} {a : α} {b : β} {x y : ByteArray}
    (hp : Parses p x a) (hf : Parses (f a) y b) : Parses (p >>= f) (x ++ y) b := by
  intro before after
  change (p _ _).bind (fun r => f r.1 _ r.2) = _
  have first := hp before (y ++ after)
  have second := hf (before ++ x) after
  simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at first second ⊢
  rw [first]
  exact second

theorem Parses.map {p : Parser α} {f : α → β} {a : α} {x : ByteArray} (hp : Parses p x a) :
    Parses (do return f (← p)) x (f a) := by
  have := hp.bind (f := fun a => Pure.pure (f a)) (.pure (f a))
  rwa [ByteArray.append_empty] at this

theorem push_eq (out : ByteArray) (b : UInt8) : out.push b = out ++ ByteArray.empty.push b := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_append, ByteArray.size_push]
  · intro i _ _
    simp [ByteArray.getElem_eq_getElem_data, ByteArray.data_append, ByteArray.push, Array.getElem_push]

theorem getElem_at {before bytes after : ByteArray} {i : Nat} (h : i < bytes.size) :
    ∃ h', (before ++ bytes ++ after)[before.size + i]'h' = bytes[i] := by
  refine ⟨by simp only [ByteArray.size_append]; omega, ?_⟩
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega)]
  simp

theorem parses_byte (b : UInt8) : Parses getByte (ByteArray.empty.push b) b := by
  intro before after
  have size : (ByteArray.empty.push b).size = 1 := rfl
  obtain ⟨h, eq⟩ := getElem_at (before := before) (bytes := ByteArray.empty.push b) (after := after) (i := 0) (by simp [size])
  simp only [Nat.add_zero] at h eq
  simp only [getByte, h, ↓reduceDIte, eq, size]
  rfl

/-- Encoders only add bytes at the end. -/
theorem putNat_eq (out : ByteArray) (n : Nat) : putNat out n = out ++ putNat .empty n := by
  induction n using Nat.strongRecOn generalizing out with
  | ind n ih =>
    rw [putNat, putNat.eq_def .empty]
    split
    · exact push_eq ..
    · rw [ih (n / 128) (by omega) (out.push _), ih (n / 128) (by omega) (ByteArray.empty.push _),
        push_eq out, ByteArray.append_assoc]

theorem getNat_step {bytes : ByteArray} {start scale value : Nat} {b : UInt8}
    (h : ∃ h, bytes[start]'h = b) : getNat scale value bytes start =
      if b < 128 then some (value + ((b.toNat % 128) <<< scale), start + 1)
      else getNat (scale + 7) (value + ((b.toNat % 128) <<< scale)) bytes (start + 1) := by
  obtain ⟨h, rfl⟩ := h
  rw [getNat.eq_def]
  simp only [h, ↓reduceDIte]

theorem byte_at (before : ByteArray) (b : UInt8) (after : ByteArray) :
    ∃ h, (before ++ ByteArray.empty.push b ++ after)[before.size]'h = b :=
  getElem_at (i := 0) (bytes := ByteArray.empty.push b) (Nat.zero_lt_one)

theorem parses_nat_from (n scale value : Nat) :
    Parses (getNat scale value) (putNat .empty n) (value + (n <<< scale)) := by
  induction n using Nat.strongRecOn generalizing scale value with
  | ind n ih =>
    intro before after
    rw [putNat]
    split
    · rename_i small
      have toNat : n.toUInt8.toNat = n := by simp; omega
      have lt : n.toUInt8 < 128 := by rw [UInt8.lt_iff_toNat_lt, toNat]; exact small
      rw [getNat_step (byte_at ..), ite_eq_left lt, toNat, Nat.mod_eq_of_lt small]
      rfl
    · rename_i large
      have toNat : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by simp; omega
      have ge : ¬ (n % 128 + 128).toUInt8 < 128 := by rw [UInt8.lt_iff_toNat_lt, toNat]; simp
      have low : (n % 128 + 128) % 128 = n % 128 := by omega
      have total : value + ((n % 128) <<< scale) + ((n / 128) <<< (scale + 7)) = value + (n <<< scale) := by
        simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.add_assoc]
        congr 1
        rw [Nat.mul_comm (2 ^ scale), ← Nat.mul_assoc, ← Nat.add_mul]
        congr 1
        omega
      rw [putNat_eq]
      have rest := ih (n / 128) (by omega) (scale + 7) (value + ((n % 128) <<< scale))
        (before ++ ByteArray.empty.push (n % 128 + 128).toUInt8) after
      have first := byte_at before (n % 128 + 128).toUInt8 (putNat .empty (n / 128) ++ after)
      have size : (ByteArray.empty.push (n % 128 + 128).toUInt8).size = 1 := rfl
      rw [total] at rest
      rw [ByteArray.append_assoc] at first
      simp only [ByteArray.append_assoc, ByteArray.size_append, size, Nat.add_assoc] at rest ⊢
      rw [getNat_step first, ite_eq_right ge, toNat, low]
      exact rest

theorem parses_nat (n : Nat) : Parses getNat (putNat .empty n) n := by
  simpa using parses_nat_from n 0 0

theorem parses_text (s : String) : Parses (getText s.utf8ByteSize) s.toUTF8 s := by
  intro before after
  have size : s.toUTF8.size = s.utf8ByteSize := rfl
  have here : (before ++ s.toUTF8 ++ after).extract before.size (before.size + s.utf8ByteSize) = s.toUTF8 := by
    have := @ByteArray.extract_append_size_add before (s.toUTF8 ++ after) 0 s.utf8ByteSize
    rw [Nat.add_zero] at this
    rw [ByteArray.append_assoc, this, ByteArray.extract_append_eq_left size.symm]
  have enough : before.size + s.utf8ByteSize ≤ (before ++ s.toUTF8 ++ after).size := by
    simp only [ByteArray.size_append, size]; omega
  have valid : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [getText, enough, ↓reduceIte, here, String.fromUTF8?, valid, ↓reduceDIte, Option.map_some, size]
  rfl

theorem putAtom_eq (out : ByteArray) (a : Atom) : putAtom out a = out ++ putAtom .empty a := by
  simp only [putAtom]
  rw [push_eq out, ByteArray.append_assoc]

theorem parses_atom (a : Atom) : Parses (getAtom a.text.utf8ByteSize) (putAtom .empty a) a := by
  refine (parses_byte a.kind.toByte).bind ?_
  simp only [Kind.ofByte?_toByte]
  exact (parses_text a.text).map

/-! ### Hashes -/

theorem get!_append {before bytes after : ByteArray} {i : Nat} (h : i < bytes.size) :
    (before ++ bytes ++ after).get! (before.size + i) = bytes.get! i := by
  obtain ⟨h', eq⟩ := getElem_at (before := before) (after := after) h
  have get : ∀ (b : ByteArray) (j : Nat) (hj : j < b.size), b.get! j = b[j] := by
    intro b j hj
    exact getElem!_pos b.data j hj
  rw [get _ _ h', get _ _ h, eq]

theorem getWord_append {before bytes after : ByteArray} {i : Nat} (h : i + 8 ≤ bytes.size) :
    getWord (before ++ bytes ++ after) (before.size + i) = getWord bytes i := by
  simp only [getWord, Nat.add_assoc]
  rw [get!_append (by omega), get!_append (by omega), get!_append (by omega), get!_append (by omega),
    get!_append (by omega), get!_append (by omega), get!_append (by omega), get!_append (by omega)]

theorem getHash_append {before bytes after : ByteArray} (h : 32 ≤ bytes.size) :
    getHash (before ++ bytes ++ after) before.size = getHash bytes 0 := by
  simp only [getHash]
  rw [getWord_append (by omega), getWord_append (by omega), getWord_append (by omega), getWord_append (by omega)]

theorem putWord_eq (out : ByteArray) (w : UInt64) : putWord out w = out ++ putWord .empty w := by
  apply ByteArray.ext
  apply Array.ext'
  simp [putWord, ByteArray.push, ByteArray.data_append]

theorem putWord_size (w : UInt64) : (putWord .empty w).size = 8 := rfl

theorem getWord_putWord (w : UInt64) : getWord (putWord .empty w) 0 = w := by
  apply UInt64.toNat_inj.mp
  have lt := w.toNat_lt
  have bytes : getWord (putWord .empty w) 0 =
      (w >>> 56).toUInt8.toUInt64 * (0x100000000000000 : UInt64) + (w >>> 48).toUInt8.toUInt64 * (0x1000000000000 : UInt64) +
      (w >>> 40).toUInt8.toUInt64 * (0x10000000000 : UInt64) + (w >>> 32).toUInt8.toUInt64 * (0x100000000 : UInt64) +
      (w >>> 24).toUInt8.toUInt64 * (0x1000000 : UInt64) + (w >>> 16).toUInt8.toUInt64 * (0x10000 : UInt64) +
      (w >>> 8).toUInt8.toUInt64 * (0x100 : UInt64) + (w >>> 0).toUInt8.toUInt64 * (1 : UInt64) := rfl
  rw [bytes]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem putHash_eq (out : ByteArray) (h : Hash) : putHash out h = out ++ putHash .empty h := by
  simp only [putHash]
  rw [putWord_eq (putWord (putWord (putWord out _) _) _), putWord_eq (putWord (putWord out _) _),
    putWord_eq (putWord out _), putWord_eq out,
    putWord_eq (putWord (putWord (putWord .empty _) _) _), putWord_eq (putWord (putWord .empty _) _),
    putWord_eq (putWord .empty _)]
  simp only [ByteArray.append_assoc]

theorem putHash_parts (h : Nat) : putHash .empty h = putWord .empty (h >>> 192).toUInt64 ++
    (putWord .empty (h >>> 128).toUInt64 ++ (putWord .empty (h >>> 64).toUInt64 ++ putWord .empty h.toUInt64)) := by
  simp only [putHash]
  rw [putWord_eq (putWord (putWord (putWord .empty _) _) _), putWord_eq (putWord (putWord .empty _) _),
    putWord_eq (putWord .empty _)]
  simp only [ByteArray.append_assoc]

theorem putHash_size (h : Hash) : (putHash .empty h).size = 32 := by
  rw [putHash_parts]
  simp only [ByteArray.size_append, putWord_size]

/-- Every 256-bit hash is read back exactly. -/
theorem getHash_putHash {h : Nat} (small : h < 2 ^ 256) : getHash (putHash .empty h) 0 = h := by
  let a := (h >>> 192).toUInt64
  let b := (h >>> 128).toUInt64
  let c := (h >>> 64).toUInt64
  let d := h.toUInt64
  have all : putHash .empty h =
      putWord .empty a ++ (putWord .empty b ++ (putWord .empty c ++ putWord .empty d)) := putHash_parts h
  have wa : getWord (putHash .empty h) 0 = a := by
    have := getWord_append (before := .empty) (bytes := putWord .empty a) (i := 0)
      (after := putWord .empty b ++ (putWord .empty c ++ putWord .empty d)) (Nat.le_refl _)
    rw [getWord_putWord, ByteArray.empty_append] at this
    rw [all]; exact this
  have wb : getWord (putHash .empty h) 8 = b := by
    have := getWord_append (before := putWord .empty a) (bytes := putWord .empty b) (i := 0)
      (after := putWord .empty c ++ putWord .empty d) (Nat.le_refl _)
    rw [getWord_putWord, ByteArray.append_assoc] at this
    rw [all]; exact this
  have wc : getWord (putHash .empty h) 16 = c := by
    have := getWord_append (before := putWord .empty a ++ putWord .empty b) (bytes := putWord .empty c) (i := 0)
      (after := putWord .empty d) (Nat.le_refl _)
    rw [getWord_putWord, ByteArray.append_assoc, ByteArray.append_assoc] at this
    rw [all]; exact this
  have wd : getWord (putHash .empty h) 24 = d := by
    have := getWord_append (before := putWord .empty a ++ putWord .empty b ++ putWord .empty c)
      (bytes := putWord .empty d) (i := 0) (after := .empty) (Nat.le_refl _)
    rw [getWord_putWord, ByteArray.append_empty, ByteArray.append_assoc, ByteArray.append_assoc] at this
    rw [all]; exact this
  simp only [getHash, Nat.zero_add, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, wa, wb, wc, wd, a, b, c, d]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  have words : ∀ n : Nat, n < 2 ^ 256 → n / 2 ^ 192 % 2 ^ 64 * 2 ^ 192 + n / 2 ^ 128 % 2 ^ 64 * 2 ^ 128 +
      n / 2 ^ 64 % 2 ^ 64 * 2 ^ 64 + n % 2 ^ 64 = n := by omega
  exact words h small

theorem getHash_lt (bytes : ByteArray) (start : Nat) : getHash bytes start < 2 ^ 256 := by
  have words : ∀ a b c d : UInt64, (a.toNat <<< 192) + (b.toNat <<< 128) + (c.toNat <<< 64) + d.toNat < 2 ^ 256 := by
    intro a b c d
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    have := d.toNat_lt
    simp only [Nat.shiftLeft_eq]
    omega
  exact words ..

/-- Every hash that the log writes has 256 bits. -/
theorem nodeHash_lt (pairs : List Pair) : nodeHash pairs < 2 ^ 256 := getHash_lt ..

theorem parses_digest {h : Hash} (small : h < 2 ^ 256) : Parses getDigest (putHash .empty h) h := by
  intro before after
  have enough : before.size + 32 ≤ (before ++ putHash .empty h ++ after).size := by
    simp only [ByteArray.size_append, putHash_size]; omega
  simp only [getDigest, enough, ↓reduceIte, getHash_append (Nat.le_of_eq (putHash_size h).symm),
    getHash_putHash small, putHash_size]

/-! ### Links, edges and lists -/

def Link.Ok (self : Nat) : Link → Prop
  | .at offset => offset < self
  | .atom _ => True

theorem putLink_eq (self : Nat) (out : ByteArray) (l : Link) : putLink self out l = out ++ putLink self .empty l := by
  cases l with
  | «at» offset => exact putNat_eq ..
  | atom a =>
    simp only [putLink]
    rw [putAtom_eq, putNat_eq, putAtom_eq (putNat .empty _), ByteArray.append_assoc]

theorem parses_back {self offset : Nat} (h : offset < self) : Parses (getBack self (self - offset)) .empty offset := by
  have : 0 < self - offset ∧ self - offset ≤ self := by omega
  have back : self - (self - offset) = offset := by omega
  simp only [getBack, this, and_self, ↓reduceIte, back]
  exact .pure _

theorem parses_link {self : Nat} {l : Link} (ok : l.Ok self) : Parses (getLink self) (putLink self .empty l) l := by
  cases l with
  | «at» offset =>
    have := (parses_nat ((self - offset) * 2)).bind (f := fun n => do
      if n % 2 = 1 then return Link.atom (← getAtom (n / 2)) else return .at (← getBack self (n / 2)))
      (b := .at offset) (y := .empty) (by
        have even : ¬ (self - offset) * 2 % 2 = 1 := by omega
        have half : (self - offset) * 2 / 2 = self - offset := by omega
        simp only [even, ↓reduceIte, half]
        exact (parses_back ok).map)
    rwa [ByteArray.append_empty] at this
  | atom a =>
    simp only [putLink]
    rw [putAtom_eq]
    refine (parses_nat _).bind ?_
    have odd : (a.text.utf8ByteSize * 2 + 1) % 2 = 1 := by omega
    have half : (a.text.utf8ByteSize * 2 + 1) / 2 = a.text.utf8ByteSize := by omega
    simp only [odd, ↓reduceIte, half]
    exact (parses_atom a).map

theorem putEdge_eq (self : Nat) (out : ByteArray) (e : Edge) : putEdge self out e = out ++ putEdge self .empty e := by
  simp only [putEdge]
  rw [putLink_eq, putLink_eq self out, putLink_eq self (putLink self .empty e.1), ByteArray.append_assoc]

theorem parses_edge {self : Nat} {e : Edge} (ok : e.1.Ok self ∧ e.2.Ok self) :
    Parses (getEdge self) (putEdge self .empty e) e := by
  simp only [putEdge]
  rw [putLink_eq]
  exact (parses_link ok.1).bind (parses_link ok.2).map

theorem foldl_eq {put : ByteArray → α → ByteArray} (append : ∀ out x, put out x = out ++ put .empty x)
    (out : ByteArray) (xs : List α) : xs.foldl put out = out ++ xs.foldl put .empty := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, append out, ih (put .empty x), ByteArray.append_assoc]

theorem putMany_eq {put : ByteArray → α → ByteArray} (append : ∀ out x, put out x = out ++ put .empty x)
    (out : ByteArray) (xs : List α) : putMany put out xs = out ++ putMany put .empty xs := by
  simp only [putMany]
  rw [foldl_eq append, putNat_eq, foldl_eq append (putNat .empty _), ByteArray.append_assoc]

theorem parses_many {get : Parser α} {put : ByteArray → α → ByteArray} {xs : List α}
    (append : ∀ out x, put out x = out ++ put .empty x) (each : ∀ x ∈ xs, Parses get (put .empty x) x) :
    Parses (getMany get) (putMany put .empty xs) xs := by
  have times : ∀ (xs found : List α), (∀ x ∈ xs, Parses get (put .empty x) x) →
      Parses (getTimes get xs.length found) (xs.foldl put .empty) (found.reverse ++ xs) := by
    intro xs
    induction xs with
    | nil =>
      intro found _
      rw [List.append_nil]
      exact Parses.pure found.reverse
    | cons x xs ih =>
      intro found each
      rw [List.foldl_cons, foldl_eq append]
      refine (each x (by simp)).bind ?_
      simpa using ih (x :: found) fun y hy => each y (by simp [hy])
  simp only [putMany]
  rw [foldl_eq append]
  exact (parses_nat _).bind (by simpa using times xs [] each)

/-! ### Records -/

/-- What the log writes: 256-bit hashes, and links that point backwards. -/
def Record.Ok (self : Nat) : Record → Prop
  | .atom _ => True
  | .full h edges => h < 2 ^ 256 ∧ ∀ e ∈ edges, e.1.Ok self ∧ e.2.Ok self
  | .fallback h _ older d => h < 2 ^ 256 ∧ older < self ∧ ∀ a ∈ d.added, a.2.1.Ok self ∧ a.2.2.Ok self

/-- Decoding an encoded record gives it back exactly, and stops where it ends. -/
theorem Record.decode_encode {self : Nat} {r : Record} (ok : r.Ok self) :
    Parses (Record.decode self) (r.encode self) r := by
  cases r with
  | atom a =>
    simp only [encode]
    rw [putAtom_eq, putNat_eq, ByteArray.append_assoc]
    exact (parses_byte 1).bind ((parses_nat _).bind (parses_atom a).map)
  | full h edges =>
    simp only [encode]
    rw [putMany_eq (putEdge_eq self), putHash_eq, ByteArray.append_assoc]
    exact (parses_byte 2).bind ((parses_digest ok.1).bind
      (parses_many (putEdge_eq self) fun e he => parses_edge (ok.2 e he)).map)
  | fallback h depth older d =>
    have append : ∀ (out : ByteArray) (x : Nat × Edge), putEdge self (putNat out x.1) x.2 =
        out ++ putEdge self (putNat .empty x.1) x.2 := by
      intro out x
      rw [putEdge_eq, putNat_eq, putEdge_eq self (putNat .empty _), ByteArray.append_assoc]
    simp only [encode]
    rw [putMany_eq append, putMany_eq putNat_eq, putNat_eq (putNat _ _), putNat_eq (putHash _ _), putHash_eq]
    simp only [ByteArray.append_assoc]
    refine (parses_byte 3).bind ((parses_digest ok.1).bind ((parses_nat _).bind ((parses_nat _).bind ?_)))
    have rest := (parses_back ok.2.1).bind (f := fun older => do
      let removed ← getMany getNat
      return Record.fallback h depth older ⟨removed, ← getMany do return (← getNat, ← getEdge self)⟩)
      ((parses_many (xs := d.removed) putNat_eq fun n _ => parses_nat n).bind
        (parses_many (xs := d.added) append fun x hx => by
          rw [putEdge_eq]
          exact (parses_nat x.1).bind (parses_edge (ok.2.2 x hx)).map).map)
    rwa [ByteArray.empty_append] at rest

/-! ### Reading part of a file

The log first reads a guess at a record's size, and reads more if decoding fails. -/

/-- If this succeeds, more bytes cannot change the result. -/
def Settled (p : Parser α) : Prop :=
  ∀ bytes more start r, p bytes start = some r → p (bytes ++ more) start = some r

theorem Settled.pure (a : α) : Settled (Pure.pure a) := fun _ _ _ _ h => h

theorem Settled.failure : Settled (failure : Parser α) := fun _ _ _ _ h => nomatch h

theorem Settled.bind {p : Parser α} {f : α → Parser β} (hp : Settled p) (hf : ∀ a, Settled (f a)) :
    Settled (p >>= f) := by
  intro bytes more start r h
  change (p _ _).bind (fun r => f r.1 _ r.2) = _ at h ⊢
  obtain ⟨x, first, second⟩ := Option.bind_eq_some_iff.mp h
  rw [hp _ more _ _ first]
  exact hf _ _ more _ _ second

theorem settled_byte : Settled getByte := by
  intro bytes more start r h
  simp only [getByte] at h ⊢
  split at h
  · rename_i lt
    have lt' : start < (bytes ++ more).size := by simp only [ByteArray.size_append]; omega
    simp only [lt', ↓reduceDIte, ByteArray.getElem_append_left lt]
    exact h
  · contradiction

theorem settled_nat (scale value : Nat) : Settled (getNat scale value) := by
  intro bytes more start r h
  induction hn : bytes.size - start using Nat.strongRecOn generalizing scale value start with
  | ind n ih =>
    rw [getNat.eq_def] at h
    split at h
    · rename_i lt
      rw [getNat_step (b := bytes[start]) ⟨by simp only [ByteArray.size_append]; omega, ByteArray.getElem_append_left lt⟩]
      simp only at h
      split at h
      · rename_i small
        rw [ite_eq_left small]
        exact h
      · rename_i large
        rw [ite_eq_right large]
        exact ih _ (by omega) _ _ _ h rfl
    · contradiction

theorem settled_text (size : Nat) : Settled (getText size) := by
  intro bytes more start r h
  simp only [getText] at h ⊢
  split at h
  · rename_i enough
    have enough' : start + size ≤ (bytes ++ more).size := by simp only [ByteArray.size_append]; omega
    have same : (bytes ++ more).extract start (start + size) = bytes.extract start (start + size) := by
      rw [ByteArray.extract_append]
      have none : more.extract (start - bytes.size) (start + size - bytes.size) = .empty := by
        rw [ByteArray.extract_eq_empty_iff]; omega
      rw [none, ByteArray.append_empty]
    rw [ite_eq_left enough', same]
    exact h
  · contradiction

theorem settled_digest : Settled getDigest := by
  intro bytes more start r h
  simp only [getDigest] at h ⊢
  split at h
  · rename_i enough
    have enough' : start + 32 ≤ (bytes ++ more).size := by simp only [ByteArray.size_append]; omega
    have get : ∀ i, i < bytes.size → (bytes ++ more).get! i = bytes.get! i := by
      intro i hi
      have := get!_append (before := .empty) (after := more) hi
      simpa using this
    have same : getHash (bytes ++ more) start = getHash bytes start := by
      simp only [getHash, getWord]
      repeat rw [get _ (by omega)]
    rw [ite_eq_left enough', same]
    exact h
  · contradiction

theorem settled_atom (size : Nat) : Settled (getAtom size) := by
  refine settled_byte.bind fun b => ?_
  split
  · exact (settled_text _).bind fun _ => .pure _
  · exact .failure

theorem settled_back (self distance : Nat) : Settled (getBack self distance) := by
  unfold getBack
  split
  · exact .pure _
  · exact .failure

theorem settled_edge (self : Nat) : Settled (getEdge self) := by
  have link : Settled (getLink self) := by
    refine (settled_nat _ _).bind fun n => ?_
    split
    · exact (settled_atom _).bind fun _ => .pure _
    · exact (settled_back _ _).bind fun _ => .pure _
  exact link.bind fun _ => link.bind fun _ => .pure _

theorem settled_many {get : Parser α} (h : Settled get) : Settled (getMany get) := by
  have times : ∀ n found, Settled (getTimes get n found) := by
    intro n
    induction n with
    | zero => exact fun found => .pure _
    | succ n ih => exact fun found => h.bind fun _ => ih _
  exact (settled_nat _ _).bind fun n => times n []

theorem Record.settled (self : Nat) : Settled (Record.decode self) := by
  refine settled_byte.bind fun b => ?_
  split
  · exact (settled_nat _ _).bind fun _ => (settled_atom _).bind fun _ => .pure _
  · exact settled_digest.bind fun _ => (settled_many (settled_edge self)).bind fun _ => .pure _
  · exact settled_digest.bind fun _ => (settled_nat _ _).bind fun _ => (settled_nat _ _).bind fun _ =>
      (settled_back _ _).bind fun _ => (settled_many (settled_nat _ _)).bind fun _ =>
        (settled_many ((settled_nat _ _).bind fun _ => (settled_edge self).bind fun _ => .pure _)).bind
          fun _ => .pure _
  · exact .failure

/-- However much of the file is read from where a record starts, decoding either fails, so that the log
reads more, or gives exactly the record that was written. -/
theorem Record.decode_part {self : Nat} {r r' : Record} {part rest after : ByteArray} {stop : Nat}
    (ok : r.Ok self) (file : r.encode self ++ after = part ++ rest)
    (decoded : Record.decode self part 0 = some (r', stop)) : r' = r ∧ stop = (r.encode self).size := by
  have whole := Record.decode_encode ok .empty after
  rw [ByteArray.empty_append, file] at whole
  have same := Record.settled self _ rest _ _ decoded
  rw [ByteArray.size_empty, Nat.zero_add] at whole
  rw [whole] at same
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  exact ⟨same.1.symm, same.2.symm⟩

end PuddingDB.Log
