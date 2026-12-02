namespace Pudding.Base64

/-- Decode base64, as the lakefile wrote the fonts. -/
def decode (s : String) : ByteArray := Id.run do
  let value := fun (c : Char) =>
    if c.isUpper then c.toNat - 65 else if c.isLower then c.toNat - 71 else if c.isDigit then c.toNat + 4
    else if c == '+' then 62 else 63
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  let mut i := 0
  while i + 3 < cs.size do
    let n := value cs[i]! * 262144 + value cs[i + 1]! * 4096 +
      (if cs[i + 2]! == '=' then 0 else value cs[i + 2]! * 64) + (if cs[i + 3]! == '=' then 0 else value cs[i + 3]!)
    out := out.push (n / 65536).toUInt8
    if cs[i + 2]! != '=' then out := out.push (n / 256 % 256).toUInt8
    if cs[i + 3]! != '=' then out := out.push (n % 256).toUInt8
    i := i + 4
  return out

end Pudding.Base64
