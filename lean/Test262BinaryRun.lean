import Test262BinaryException
import Test262BinaryRead

/-!
Only successful assertions advance to the next statement. All variable
declarations are instantiated before the first initializer. The remaining
language cannot inspect the unobservable call frame of a throws callback
or the ephemeral catch binding on a passing path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def declareAll : Program → World → World
  | [],h => h
  | .hoisted x c :: more,h =>
    let (v,u) := generate h c
    declareAll more (put u x v)
  | .declare x _ :: more,h =>
    declareAll more (if (lookup h x).isSome then h else put h x .undef)
  | _ :: more,h => declareAll more h

def normal (out : Step) (k : V → World → Option World) : Option World :=
  match out with
  | some (.ok v,t) => k v t
  | _ => none

def expect (out : Step) (e : Fault) : Option World :=
  match out with
  | some (.error err,t) => if e = err then some t else none
  | _ => none

theorem expect_iff : expect out e = some t ↔ out = some (.error e,t) := by
  constructor
  · intro ok
    cases out with
    | none => cases ok
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c with
      | ok => cases ok
      | error f =>
        rw [expect] at ok
        split at ok
        · next eq => cases ok; rw [eq]
        · cases ok
  · intro eq; rw [eq,expect,ite_eq_left rfl]

def tolerate (out : Step) (e : Fault) : Option World :=
  match out with
  | some (.ok _,t) => some t
  | _ => expect out e

theorem tolerate_iff : tolerate out e = some t ↔
    (∃ v, out = some (.ok v,t)) ∨ out = some (.error e,t) := by
  constructor
  · intro ok
    cases out with
    | none => cases ok
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c with
      | ok v => cases ok; exact .inl ⟨v,rfl⟩
      | error f => exact .inr ((expect_iff (out := some (.error f,h)) (e := e)).mp ok)
  · rintro (⟨v,eq⟩|eq)
    · rw [eq]; rfl
    · rw [eq]; exact expect_iff.mpr rfl

theorem normal_iff {k : V → World → Option World} :
    normal out k = some t ↔ ∃ v u, out = some (.ok v,u) ∧ k v u = some t := by
  constructor
  · intro ok
    cases out with
    | none => cases ok
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c with
      | error => cases ok
      | ok v => exact ⟨v,h,rfl,ok⟩
  · rintro ⟨v,u,h,rest⟩; rw [h]; exact rest

def advance (s : Bool) (h : World) : Statement → Option World
  | .hoisted .. | .declare _ none => some h
  | .declare x (some v) => normal (evaluate s v h) fun a t => some (put t x a)
  | .evaluate expr => normal (evaluate s expr h) fun _ t => some t
  | .rejectIf p _ => normal (evaluate s p h) fun v t =>
    if ObjectBox.truth v then none else some t
  | .check expr => normal (evaluate s expr h) fun v t =>
    if v = flag true then some t else none
  | .same positive x y => normal (evaluate s x h) fun a t =>
    normal (evaluate s y t) fun b u =>
      if decide (a = b) = positive then some u else none
  | .raisesUser name expr => expectUser h name (evaluate s expr h)
  | .tolerated e body .. => tolerate (evaluate s body h) e
  | .raises e body | .caught e body .. => expect (evaluate s body h) e

def Passed (s : Bool) (h t : World) : Statement → Prop
  | .hoisted .. | .declare _ none => h = t
  | .declare x (some v) => ∃ a u, evaluate s v h = some (.ok a,u) ∧ put u x a = t
  | .evaluate expr => ∃ v, evaluate s expr h = some (.ok v,t)
  | .rejectIf p _ => ∃ v, evaluate s p h = some (.ok v,t) ∧ ObjectBox.truth v = false
  | .check expr => evaluate s expr h = some (.ok (flag true),t)
  | .same positive x y => ∃ a u b,
      evaluate s x h = some (.ok a,u) ∧ evaluate s y u = some (.ok b,t) ∧
      decide (a = b) = positive
  | .raisesUser name expr => ExpectedUser h name (evaluate s expr h) t
  | .tolerated e body .. => (∃ v, evaluate s body h = some (.ok v,t)) ∨
      evaluate s body h = some (.error e,t)
  | .raises e body | .caught e body .. => evaluate s body h = some (.error e,t)

theorem advance_iff : advance s h st = some t ↔ Passed s h t st := by
  cases st with
  | raises | caught => exact expect_iff
  | tolerated => exact tolerate_iff
  | hoisted => exact Option.some.injEq _ _ |>.to_iff
  | raisesUser => exact expectUser_iff
  | declare x init =>
    cases init with
    | none => exact Option.some.injEq _ _ |>.to_iff
    | some v =>
      rw [advance,Passed,normal_iff]
      constructor
      · rintro ⟨a,u,ev,eq⟩
        exact ⟨a,u,ev,Option.some.inj eq⟩
      · rintro ⟨a,u,ev,eq⟩
        exact ⟨a,u,ev,congrArg some eq⟩
  | evaluate expr =>
    rw [advance,Passed,normal_iff]
    constructor
    · rintro ⟨v,u,ev,eq⟩; cases eq; exact ⟨v,ev⟩
    · rintro ⟨v,ev⟩; exact ⟨v,t,ev,rfl⟩
  | check expr =>
    rw [advance,Passed,normal_iff]
    constructor
    · rintro ⟨v,u,ev,post⟩
      split at post
      · next eq => cases post; rw [eq] at ev; exact ev
      · cases post
    · intro ev; exact ⟨_,_,ev,ite_eq_left rfl⟩
  | rejectIf p msg =>
    rw [advance,Passed,normal_iff]
    constructor
    · rintro ⟨v,u,ev,post⟩
      cases tr : ObjectBox.truth v <;> rw [tr] at post
      · cases post; exact ⟨v,ev,tr⟩
      · cases post
    · rintro ⟨v,ev,tr⟩
      refine ⟨v,t,ev,?_⟩
      rw [tr]; rfl
  | same pos x y =>
    rw [advance,Passed,normal_iff]
    constructor
    · rintro ⟨a,u,left,rest⟩
      obtain ⟨b,w,right,post⟩ := normal_iff.mp rest
      split at post
      · next eq => cases post; exact ⟨a,u,b,left,right,eq⟩
      · cases post
    · rintro ⟨a,u,b,left,right,eq⟩
      exact ⟨a,u,left,normal_iff.mpr ⟨b,t,right,ite_eq_left eq⟩⟩

end JsProof.Test262.BinaryScript
