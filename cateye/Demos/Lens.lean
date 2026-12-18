import Cateye

namespace Demos.Lens

@[viz_label "\\mathrm{City}"]
inductive City where | london | paris | tokyo

@[viz_label "\\mathrm{Address}"]
structure Address where
  city : City
  street : Nat

@[viz_label "\\mathrm{Account}"]
structure Account where
  address : Address
  identifier : Nat

@[viz_label "\\mathrm{address}"]
def readAddress (s : Account) : Address := s.address
@[viz_label "\\mathrm{setAddress}"]
def writeAddress (p : Account × Address) : Account := { p.1 with address := p.2 }
@[viz_label "\\mathrm{city}"]
def readCity (a : Address) : City := a.city
@[viz_label "\\mathrm{setCity}"]
def writeCity (p : Address × City) : Address := { p.1 with city := p.2 }

/-- Lens composition: focus through the address into its city. -/
@[viz_label "\\mathrm{accountCity}"]
def accountCity (s : Account) : City := readCity (readAddress s)
@[viz_label "\\mathrm{setAccountCity}"]
def writeAccountCity (p : Account × City) : Account :=
  writeAddress (p.1, writeCity (readAddress p.1, p.2))

theorem addressLens : Cateye.IsLens Account Address readAddress writeAddress where
  get_put _ _ := rfl
  put_get s := by cases s; rfl
  put_put _ _ _ := rfl

theorem cityLens : Cateye.IsLens Address City readCity writeCity where
  get_put _ _ := rfl
  put_get s := by cases s; rfl
  put_put _ _ _ := rfl

theorem composedLens : Cateye.IsLens Account City accountCity writeAccountCity where
  get_put _ _ := rfl
  put_get s := by cases s with | mk a i => cases a; rfl
  put_put _ _ _ := rfl

@[viz_label "\\mathrm{getPut}"]
theorem read_after_write (s : Account) (c : City) : accountCity (writeAccountCity (s, c)) = c :=
  composedLens.get_put s c
@[viz_label "\\mathrm{putGet}"]
theorem write_back (s : Account) : writeAccountCity (s, accountCity s) = s :=
  composedLens.put_get s
@[viz_label "\\mathrm{putPut}"]
theorem last_write_wins (s : Account) (a b : City) :
    writeAccountCity (writeAccountCity (s, a), b) = writeAccountCity (s, b) :=
  composedLens.put_put s a b

/-- An external morphism remains connected when the composed lens is collapsed. -/
@[viz_label "\\mathrm{receipt}"]
structure Receipt where
  number : Nat

def receipt (s : Account) : Receipt := ⟨s.identifier⟩

end Demos.Lens
