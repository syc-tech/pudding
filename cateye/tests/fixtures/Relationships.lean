import Cateye

namespace UnrelatedNames

inductive Start where | one | two
inductive Finish where | yes | no

def send : Start → Finish | .one => .yes | .two => .no
def receive : Finish → Start | .yes => .one | .no => .two
def keepStart (x : Start) := x
def keepFinish (x : Finish) := x

theorem reversible : Cateye.IsIsomorphism Start Finish send receive where
  left_inverse x := by cases x <;> rfl
  right_inverse x := by cases x <;> rfl

theorem unfinishedLeft (x : Start) : receive (send x) = x := sorry

theorem unfinishedIso : Cateye.IsIsomorphism Start Finish send receive where
  left_inverse := unfinishedLeft
  right_inverse x := by cases x <;> rfl

axiom assumedIso : Cateye.IsIsomorphism Start Finish send receive

-- A non-discrete diagram: Start --send--> Finish.
def objects : Fin 2 → Type := Fin.cases Start (fun _ => Finish)

def arrowDiagram : Cateye.FiniteDiagram 2 1 where
  obj := objects
  source _ := 0
  target _ := 1
  map _ := send

def incoming : (i : Fin 2) → Start → arrowDiagram.obj i :=
  Fin.cases keepStart (fun _ => send)

def outgoing : (i : Fin 2) → arrowDiagram.obj i → Finish :=
  Fin.cases send (fun _ => keepFinish)

-- The source is the limit of a single-arrow diagram.
theorem sourceLimit : Cateye.IsLimit arrowDiagram Start incoming where
  commutes _ _ := rfl
  universal _T cone commute := by
    refine ⟨cone 0, ?_, ?_⟩
    · intro i t
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · have hj : j = 0 := Subsingleton.elim j 0
        subst j
        exact commute 0 t
    · intro k hk
      funext t
      exact hk 0 t

-- The target is the colimit of a single-arrow diagram.
theorem targetColimit : Cateye.IsColimit arrowDiagram Finish outgoing where
  commutes _ _ := rfl
  universal _T cocone commute := by
    refine ⟨cocone 1, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact commute 0
      · have hj : j = 0 := Subsingleton.elim j 0
        subst j
        intro x; rfl
    · intro k hk
      funext x
      exact hk 1 x

theorem unfinishedLimit : Cateye.IsLimit arrowDiagram Start incoming := sorry
theorem unfinishedColimit : Cateye.IsColimit arrowDiagram Finish outgoing := sorry

-- Empty diagrams: terminal and initial objects have no required arrows.
def emptyDiagram : Cateye.FiniteDiagram 0 0 where
  obj := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  map e := Fin.elim0 e

def noIncoming (i : Fin 0) : Unit → emptyDiagram.obj i := Fin.elim0 i
def noOutgoing (i : Fin 0) : emptyDiagram.obj i → Empty := Fin.elim0 i

theorem terminal : Cateye.IsLimit emptyDiagram Unit noIncoming where
  commutes e := Fin.elim0 e
  universal _T _ _ := ⟨fun _ => (), fun i => Fin.elim0 i,
    fun _k _ => funext (fun _ => Subsingleton.elim _ _)⟩

theorem initial : Cateye.IsColimit emptyDiagram Empty noOutgoing where
  commutes e := Fin.elim0 e
  universal _T _ _ := ⟨Empty.elim, fun i => Fin.elim0 i,
    fun _k _ => funext (fun x => Empty.elim x)⟩

def observe (s : Start) : Start := s
def overwrite (p : Start × Start) : Start := p.2

theorem lawfulFocus : Cateye.IsLens Start Start observe overwrite where
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

theorem incompleteFocus : Cateye.IsLens Start Start observe overwrite := sorry

theorem parameterTheorem (A B : Type) (f : A → B) : True := True.intro

end UnrelatedNames

#cateye UnrelatedNames to ".cateye/relationships-test.json"

#cateye_theorem UnrelatedNames.parameterTheorem to ".cateye/theorem-context-test.json"
