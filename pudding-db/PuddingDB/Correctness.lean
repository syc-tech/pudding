import PuddingDB.Value

/-! What structural matching means, and a proof that the matcher implements exactly that. -/

namespace PuddingDB

/-- `Matches schema shape value` defines when a value has the structure of one shape in a schema. -/
inductive Matches (schema : Schema) : Nat → Value → Prop where
  | any {shape value} (h : schema.shapes[shape]? = some .any) : Matches schema shape value
  | str {shape s} (h : schema.shapes[shape]? = some .str) : Matches schema shape (.str s)
  | int {shape n} (h : schema.shapes[shape]? = some .int) : Matches schema shape (.int n)
  | nat {shape n} (h : schema.shapes[shape]? = some .nat) (nonneg : 0 ≤ n) : Matches schema shape (.int n)
  | seq {shape item items} (h : schema.shapes[shape]? = some (.seq item))
      (each : ∀ v ∈ items, Matches schema item v) : Matches schema shape (.seq items)
  | ctor {shape ctors name args entry} (next : String × Value → Nat)
      (h : schema.shapes[shape]? = some (.sum ctors))
      (found : ctors.find? (·.1 == name) = some entry)
      (names : entry.2.map Prod.fst = args.map Prod.fst)
      (fields : ∀ arg ∈ args, ∃ key, entry.2.find? (·.1 == arg.1) = some (key, next arg))
      (each : ∀ arg ∈ args, Matches schema (next arg) arg.2) : Matches schema shape (.ctor name args)

theorem accepts_of_matches {schema : Schema} {shape : Nat} {value : Value}
    (h : Matches schema shape value) : schema.accepts shape value = true := by
  induction h with
  | any h => unfold Schema.accepts; simp [h]
  | str h => unfold Schema.accepts; simp [h]
  | int h => unfold Schema.accepts; simp [h]
  | nat h nonneg => unfold Schema.accepts; simp [h, nonneg]
  | seq h _ ih =>
    unfold Schema.accepts
    simp only [h]
    rw [Array.all_eq_true_iff_forall_mem]
    rintro ⟨v, hv⟩ _
    exact ih v hv
  | ctor next h found names fields _ ih =>
    unfold Schema.accepts
    simp only [h, found, names, beq_self_eq_true, Bool.true_and]
    rw [Array.all_eq_true_iff_forall_mem]
    rintro ⟨arg, harg⟩ _
    obtain ⟨key, hkey⟩ := fields arg harg
    simp only [hkey]
    exact ih arg harg

theorem matches_of_accepts {schema : Schema} (value : Value) (shape : Nat)
    (h : schema.accepts shape value = true) : Matches schema shape value := by
  have smaller : ∀ w n, sizeOf w < sizeOf value → schema.accepts n w = true → Matches schema n w :=
    fun w n _ hw => matches_of_accepts w n hw
  unfold Schema.accepts at h
  split at h
  · exact .any ‹_›
  · exact .str ‹_›
  · exact .int ‹_›
  · exact .nat ‹_› (of_decide_eq_true h)
  · rename_i item items hs
    rw [Array.all_eq_true_iff_forall_mem] at h
    refine .seq hs fun v hv => smaller v item ?_ (h ⟨v, hv⟩ (Array.mem_attach _ _))
    have := Array.sizeOf_lt_of_mem hv
    first
      | (simp; omega)
      | (subst_vars; simp; omega)
  · rename_i ctors name args hs
    split at h
    · contradiction
    · rename_i key fields found
      rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
      obtain ⟨names, each⟩ := h
      have step : ∀ arg ∈ args, ∃ k n, fields.find? (·.1 == arg.1) = some (k, n) ∧
          schema.accepts n arg.2 = true := by
        intro arg harg
        have := each ⟨arg, harg⟩ (Array.mem_attach _ _)
        simp only at this
        split at this
        · contradiction
        · exact ⟨_, _, ‹_›, this⟩
      refine .ctor (fun arg => ((fields.find? (·.1 == arg.1)).map Prod.snd).getD 0) hs found names ?_ ?_
      · intro arg harg
        obtain ⟨k, n, hf, _⟩ := step arg harg
        exact ⟨k, by simp [hf]⟩
      · intro arg harg
        obtain ⟨k, n, hf, ok⟩ := step arg harg
        have inArgs := Array.sizeOf_lt_of_mem harg
        have inPair : sizeOf arg.2 < sizeOf arg := by cases arg; simp; omega
        have result : Matches schema n arg.2 := by
          refine smaller arg.2 n ?_ ok
          first
            | (simp; omega)
            | (subst_vars; simp; omega)
        simpa [hf] using result
  · contradiction
termination_by sizeOf value
decreasing_by assumption

/-- The matcher accepts a value exactly when the definition says it matches. -/
theorem accepts_iff_matches {schema : Schema} {shape : Nat} {value : Value} :
    schema.accepts shape value = true ↔ Matches schema shape value :=
  ⟨matches_of_accepts value shape, accepts_of_matches⟩

/-- The one empty sequence matches every sequence type, whatever its item type. -/
theorem empty_matches_every_sequence {schema : Schema} {shape item : Nat}
    (h : schema.shapes[shape]? = some (.seq item)) : Matches schema shape (.seq #[]) :=
  .seq h (by simp)

end PuddingDB
