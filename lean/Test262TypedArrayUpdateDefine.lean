import Test262TypedArrayUpdatePut

/-! Reflect and Object expose the same internal definition outcome
differently. Incoming fields are either exact literals or a previously
captured own descriptor. Conversion and descriptor validation must
succeed before entering the integer-indexed definition rule. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State DefineAt permits)
open TypedArrayIndex (Classified)
open Values (Number)

def define (a : Image) (n : Number) (d : Fields) : Option (Verdict × Image) :=
  match a.index n with
  | none => some (.normal false,a)
  | some _ =>
    if permits d then
      match d.value with
      | none => some (.normal true,a)
      | some v => put a n v
    else some (.normal false,a)

variable {S : Type} {a b : Image} {c : Layout} {s : State S} {n : Number}
  {d : Fields} {answer : Verdict}

theorem Mirrors.define (initial : Mirrors a c s) (ok : define a n d = some (answer,b)) :
    ∃ t, DefineAt abrupt c s n d (answer,t) ∧ Mirrors b c t := by
  rw [TypedArrayUpdate.define] at ok
  cases found : a.index n with
  | none =>
    rw [found] at ok;cases ok
    exact ⟨s,.invalid (initial.missing found),initial⟩
  | some i =>
    rw [found] at ok;dsimp only at ok
    have valid := initial.valid.mp found
    cases permit : permits d with
    | false => rw [permit] at ok;cases ok;exact ⟨s,.denied valid permit,initial⟩
    | true =>
      rw [ite_eq_left permit] at ok
      have eligible := TypedArrayWrite.eligible_iff.mp permit
      cases val : d.value with
      | none =>
        rw [val] at ok;cases ok
        exact ⟨s,.empty valid eligible val,initial⟩
      | some v =>
        rw [val] at ok
        obtain ⟨t,wrote,after⟩ := initial.put ok
        exact ⟨t,.value valid eligible val wrote,after⟩

inductive Input where
  | literal (fields : Fields)
  | captured
  deriving Repr, Lean.ToExpr

def Input.resolve (saved : Option Descriptor) : Input → Option Fields
  | .literal fields => some fields
  | .captured => saved.map Fields.full

inductive Event where
  | set (value : Objects.Value)
  | define (object : Bool) (source : Input)
  deriving Repr, Lean.ToExpr

def report (object : Bool) : Verdict → Verdict
  | .normal false => if object then .typeError else .normal false
  | out => out

theorem object_result (id : ObjectId) (answer : Verdict) :
    TypedArrayWrite.orThrow id answer =
      match report true answer with
      | .normal _ => .normal (.object id)
      | .typeError => .typeError
      | .throwValue v => .throwValue v := by
  cases answer with
  | normal b => cases b <;> rfl
  | typeError | throwValue => rfl

def attempt (a : Image) (n : Number) (saved : Option Descriptor) :
    Event → Option (Verdict × Image)
  | .set v => put a n v
  | .define owner input => do
    let fields ← input.resolve saved
    if fields.valid then
      let (result,after) ← define a n fields
      return (report owner result,after)
    else none

inductive Invoked (c : Layout) (s : State S) (key : Key) (saved : Option Descriptor) :
    Event → Verdict → State S → Prop where
  | set : (∀ call : Calls S, TypedArrayWrite.setIndexed abrupt call c s key v (.object c.id) =
      some (result,t)) → Invoked c s key saved (.set v) result t
  | define {input : Input} {fields : Fields} : input.resolve saved = some fields →
      fields.valid = true → TypedArrayWrite.defineIndexed abrupt c s key fields = some (result,t) →
      Invoked c s key saved (.define owner input) (report owner result) t

theorem Mirrors.attempt (initial : Mirrors a c s) (tag : Classified key (.numeric n))
    (ok : attempt a n saved event = some (answer,b)) :
    ∃ t, Invoked c s key saved event answer t ∧ Mirrors b c t := by
  cases event with
  | set v =>
    obtain ⟨t,wrote,after⟩ := initial.put ok
    exact ⟨t,.set (fun _ => TypedArrayWrite.indexed_iff.mpr ⟨n,tag,.same rfl wrote⟩),after⟩
  | define owner input =>
    obtain ⟨fields,read,body⟩ := Assign.bind_some_iff.mp ok
    split at body
    · rename_i valid
      obtain ⟨⟨result,last⟩,defined,observed⟩ := Assign.bind_some_iff.mp body
      cases observed
      obtain ⟨t,effect,after⟩ := initial.define defined
      exact ⟨t,.define read valid (TypedArrayWrite.define_iff.mpr ⟨n,tag,effect⟩),after⟩
    · cases body

end JsProof.Test262.TypedArrayUpdate
