import JModelThisPath

/-!
A failed first check suppresses the right operand. A throwing guard
and a failed assertion remain distinct observable results. The normal
cases retain the exact call count from the parsed source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ThisPath
open Test262 Test262.ThisNest
open DescriptorScripts (Store V)
open FunctionThis (initial)
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {h t : Store} {mode : Bool} {p : ThisNest.Program} {e : Events}

def finish (p : ThisNest.Program) (vs : List V) : Code Store Events :=
  match p,vs with
  | .single _ guard,[v] => .done (checkOne guard v)
  | .nested _ _ rhs kind,[caller,inner] => .done (observe inner caller rhs kind)
  | _,_ => .blocked "unexpected receiver count"

def evaluate (mode : Bool) (p : ThisNest.Program) :=
  (descend mode p.path).bind (finish p)

theorem evaluated (mode : Bool) (p : ThisNest.Program) (h : Store) :
    Ends (evaluate mode p) h (ThisNest.result mode p) h := by
  refine AsyncMachine.bind.mpr ⟨_,_,enters ..,?_⟩
  cases p <;> exact AsyncMachine.relation.mpr .done

theorem effects :
    Ends (evaluate mode p) h e t ↔ execute mode p = some e ∧ h = t := by
  rw [ThisNest.deterministic,Option.some.injEq]
  constructor
  · exact AsyncMachine.unique (evaluated mode p h)
  · rintro ⟨rfl,rfl⟩
    exact evaluated ..

theorem conditional {outer leaf : Closure} {rhs : ThisNest.Predicate} {kind : Finish}
    (run : Ends (evaluate mode (.nested outer leaf rhs kind)) h e t) :
    let parent := outer.mode mode
    let inner := leaf.mode parent
    (inner = false → e.second = none ∧
      e.completion = (if kind = .guarded then .threw else .failedAssertion)) ∧
    (inner = true → e.second = some (rhs.operand (bare parent))) := by
  obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (evaluated ..) run
  dsimp only [ThisNest.result]
  constructor
  · intro no
    rw [no]
    exact short_circuit ..
  · intro yes
    rw [yes]
    exact continues ..

def Result (mode : Bool) (p : ThisNest.Program) :=
  ∃ out, Ends (evaluate mode p) initial out initial ∧ out.completion = .normal ∧
    out.checked.length = p.count ∧ out.first = GeneratorMeta.str "undefined" ∧
    (∀ a b test f, p = .nested a b test f → out.second = some test.desired) ∧
    ∀ left right, p.path = left ++ right →
      ∃ front back, Ends (descend mode left) initial front initial ∧
        Ends (descend (effective mode left) right) initial back initial ∧
        front ++ back = values mode p.path

theorem result_iff : Result mode p ↔ ∃ out, ThisNest.Runs mode p out := by
  constructor
  · rintro ⟨out,done,normal,_⟩
    exact ⟨out,(effects.mp done).1,normal⟩
  · rintro ⟨out,run⟩
    obtain ⟨len,first,more⟩ := run.observed
    refine ⟨out,effects.mpr ⟨run.actual,rfl⟩,run.finished,len,first,more,?_⟩
    intro left right path
    rw [path]
    exact ⟨_,_,enters ..,enters ..,(concat ..).symm⟩

theorem success :
    Result mode p ↔
      (mode = true ∨ ∃ c ∈ p.path, c.directive = true) ∧ p.expected mode = true :=
  result_iff.trans (ThisNest.runs_iff ..)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    ThisNest.Pass mode src ↔ Accepted sys w ThisNest.lex ThisNest.parse
      mode src (Result mode) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,out,lex,read,run⟩
    exact ⟨ts,p,lex,read,result_iff.mpr ⟨out,run⟩⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    obtain ⟨out,run⟩ := result_iff.mp ok
    exact ⟨ts,p,out,lex,read,run⟩

end JsProof.JSCert.Registered.ThisPath
