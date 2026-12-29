import Test262JSONInheritedVisit

/-! The installed prototype property is present during construction
and internalization. Afterwards the script deletes it. The fresh
property on the result and the unchanged length of Array.prototype
are checked in the final heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONInherited
open Objects JSONInspection JSONAmbient
open Values (Datum)
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)

def afterVisit (p : Program) (v : V) (i : ObjectId) : Outcome Phase V → Bool
  | (.normal (.object owner),s) =>
    match s.extra with
    | .seen readFrom image =>
      decide (owner = i) && decide (readFrom = i) && active p.site i v image &&
        (clean p.site s).any fun t =>
          removed p.site t && restored p.site i v t && observed t i p.checks
    | _ => false
  | _ => false

inductive Final (p : Program) (v : V) (i : ObjectId) : Outcome Phase V → Prop where
  | inherited {s : Heap Phase} (phase : s.extra = .seen i image)
      (missing : ∃ o, image.node i = some o ∧ o.own p.site.key = none ∧
        o.prototype = some p.site.id)
      (read : ∀ calls, Get calls image i p.site.key (.object i) 2 (.normal v,image))
      (cleanup : Deletion.Removed s p.site.id p.site.key (.normal true,t))
      (absent : removed p.site t = true) (own : restored p.site i v t = true)
      (checked : ∀ q ∈ p.checks, Answer t i q) :
      Final p v i (.normal (.object i),s)

theorem final_visit {p v i out} (ok : afterVisit p v i out = true) : Final p v i out := by
  obtain ⟨c,s⟩ := out
  cases c with
  | throwValue | typeError => cases ok
  | normal result =>
    cases result with
    | primitive | symbol => cases ok
    | object j =>
      rw [afterVisit] at ok
      cases tag : s.extra with
      | ready | erased => rw [tag] at ok; cases ok
      | seen receiver image =>
        rw [tag] at ok
        obtain ⟨earlier,later⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨ids,found⟩ := Bool.and_eq_true_iff.mp earlier
        obtain ⟨own,read⟩ := Bool.and_eq_true_iff.mp ids
        have ret : j = i := of_decide_eq_true own
        have idEq : receiver = i := of_decide_eq_true read
        subst j receiver
        cases clear : clean p.site s with
        | none => rw [clear] at later; cases later
        | some t =>
          rw [clear] at later
          obtain ⟨state,claims⟩ := Bool.and_eq_true_iff.mp later
          obtain ⟨gone,back⟩ := Bool.and_eq_true_iff.mp state
          obtain ⟨missing,access⟩ := active_get found
          exact .inherited tag missing access (cleaned clear) gone back (observations claims)

def run (p : Program) (live : Store) (i : ObjectId) (input : Store) :=
  Reviver.start (world p input) 64 .es2025 0
    (JSONReviver.initial (substitute live input) Phase.ready) (.object i)

def check (p : Program) : Bool :=
  p.literal.eval.any fun d =>
    (install p.site (.primitive d)).any fun live =>
      decide (live.nodes.length = ModuleJSON.Data.initial.nodes.length) &&
      match JSONGrammar.parseText p.source with
      | some (.normal (.object i) input) =>
        (run p live i input).any (afterVisit p (.primitive d) i)
      | _ => false

def Verified (p : Program) :=
  ∃ d live i input out,
    p.literal.eval = some d ∧ Installed (.primitive d) p.site live ∧
    JSONGrammar.Valid p.source ∧ JSONHeap.Created input ∧
    Actual live p.source (.object i) (substitute live input) ∧
    Reviver.Both (world p input) 64 0 (JSONReviver.initial (substitute live input) Phase.ready)
      (.object i) out ∧ Final p (.primitive d) i out

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases lit : p.literal.eval with
  | none => rw [lit] at ok; cases ok
  | some d =>
    rw [lit] at ok
    dsimp only [Option.any] at ok
    cases plant : install p.site (.primitive d) with
    | none => rw [plant] at ok; cases ok
    | some live =>
      rw [plant] at ok
      obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp ok
      cases parsed : JSONGrammar.parseText p.source with
      | none => rw [parsed] at ok; cases ok
      | some result =>
        rw [parsed] at ok
        cases result with
        | syntaxError | typeError => cases ok
        | normal root input =>
          cases root with
          | primitive | symbol => cases ok
          | object i =>
            dsimp only at ok
            cases step : run p live i input with
            | none => rw [step] at ok; cases ok
            | some out =>
              rw [step] at ok
              obtain ⟨validText,meaning⟩ := JSONGrammar.parsed_text parsed
              have memory := JSONHeap.created meaning
              cases meaning with
              | container body =>
                exact ⟨d,live,i,input,out,lit,installed plant,validText,memory,
                  actual (of_decide_eq_true size) body,
                  (Reviver.both_iff (independent p input)).mp step,final_visit ok⟩

end JsProof.Test262.JSONInherited
