import Test262TryCatchDeclaration

/-!
The first handler compares the numerical property on its bound object. Read expObj again only after resetting the observation flag. The new lookup must throw a genuine ReferenceError. The second handler inspects its prototype chain before setting the flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)
def num (n : Nat) := Datum.number (.ofNat n)
def flag (b : Bool) := Objects.Value.primitive (.flag b)

def before (n : Nat) : World :=
  realm [global "o" (.object 2),global "catchAccessed" (flag false)] []
    {prototype := some 0,properties := [field "foo" (.primitive (num n))]}

def inspect (strict : Bool) (n : Nat) : Action := fun s => do
  let value ← fetch strict "expObj" s
  let .primitive (.number x) ← property s value "foo" | none
  assign strict "catchAccessed" (flag (Harness.strict (.number x) (num n))) s

def first (strict : Bool) (n : Nat) := catchAs "expObj" (inspect strict n)

def second (strict : Bool) := catchAs "e" (fun s => do
  let err ← fetch strict "e" s
  let right ← referenceCheck s err
  assign strict "catchAccessed" (flag right) s)

def step (strict : Bool) (x y : Nat) (s : World) : Option World := do
  let t ← accept ((Seed.data (num x)).attempt strict) (first strict y) s
  let someFlag ← fetch strict "catchAccessed" t
  let .primitive (.flag true) := someFlag | none
  write strict "catchAccessed" (flag false) t

def examined (strict : Bool) (x y : Nat) : Option V := do
  let u ← step strict x y (before x)
  let t ← accept (read strict "expObj") (second strict) u
  fetch strict "catchAccessed" t

def Examined (strict : Bool) (x y : Nat) : Prop :=
  ∃ t u w, Accepted ((Seed.data (num x)).attempt strict) (first strict y) (before x) t ∧
    fetch strict "catchAccessed" t = some (flag true) ∧
    write strict "catchAccessed" (flag false) t = some u ∧
    Accepted (read strict "expObj") (second strict) u w ∧
    fetch strict "catchAccessed" w = some (flag true)

theorem examined_iff {strict x y} : examined strict x y = some (flag true) ↔ Examined strict x y := by
  constructor
  · intro hit
    obtain ⟨u,stepped,hit⟩ := unpack hit
    obtain ⟨w,flow,done⟩ := unpack hit
    obtain ⟨t,firstHit,stepped⟩ := unpack stepped
    obtain ⟨v,test,reset⟩ := unpack stepped
    cases v with
    | primitive a =>
      cases a with
      | flag b =>
        cases b with
        | false => cases reset
        | true => exact ⟨t,u,w,accept_iff.mp firstHit,test,reset,accept_iff.mp flow,done⟩
      | _ => cases reset
    | _ => cases reset
  · rintro ⟨_,_,_,initial,test,reset,flow,done⟩
    exact repack (repack (accept_iff.mpr initial) (repack test reset))
      (repack (accept_iff.mpr flow) done)

theorem expired {strict x y u} (ok : step strict x y (before x) = some u) :
    read strict "expObj" u = some (.thrown (.object 5),u) := by
  obtain ⟨t,firstHit,stepped⟩ := unpack ok
  have initial : accept ((Seed.data (num x)).attempt strict) (first strict y) (before x) =
      some (realm [global "o" (.object 2),global "catchAccessed"
        (flag (Harness.strict (num x) (num y)))] []
        {prototype := some 0, properties := [field "foo" (.primitive (num x))]}) := by
    cases strict <;> rfl
  rw [initial] at firstHit
  cases firstHit
  obtain ⟨v,test,reset⟩ := unpack stepped
  cases v with
  | primitive a =>
    cases a with
    | flag b =>
      cases b with
      | false => cases reset
      | true =>
        have written : write strict "catchAccessed" (flag false)
            (realm [global "o" (.object 2),global "catchAccessed"
              (flag (Harness.strict (num x) (num y)))] []
              {prototype := some 0, properties := [field "foo" (.primitive (num x))]}) =
            some (before x) := by cases strict <;> rfl
        change write strict _ _ _ = some u at reset
        rw [written] at reset
        cases reset
        cases strict <;> rfl
    | _ => cases reset
  | _ => cases reset

end JsProof.Test262.TryCatch
