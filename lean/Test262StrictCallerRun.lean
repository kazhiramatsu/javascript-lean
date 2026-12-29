import Test262StrictCallerRoute

/-! ECMA-262 (2025) sections 10.2.4 and 17.1. The strict leaf
inherits a throwing accessor from Function.prototype. The proof works
for any sharing of the four thrower slots, including the standard one.
A read of the ordinary own name is a normal completion instead. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller
open Objects
open FunctionAccess (Layout Log invoke realm readEvent receiver property)

def Field.key : Field → Key
  | .restricted k => property k
  | .ownName => GeneratorMeta.key "name"

def Field.read (a : Layout) (name : String) (log : Log) (field : Field) :=
  get invoke (realm a (.ordinary name) log) 6 field.key receiver 2

def Field.outcome (a : Layout) (name : String) (log : Log) : Field →
    Outcome Log Objects.Value
  | .restricted k => (.typeError,realm a (.ordinary name) (log ++ [readEvent a k]))
  | .ownName => (.normal (GeneratorMeta.str name),realm a (.ordinary name) log)

theorem access (a : Layout) (name : String) (log : Log) (field : Field) :
    Get invoke (realm a (.ordinary name) log) 6 field.key receiver 2
      (field.outcome a name log) := by
  cases field with
  | restricted key => exact FunctionAccess.getter a _ key log
  | ownName =>
    exact ⟨_,.own rfl (FunctionAccess.callable_shape name).2.2,.data⟩

theorem exact_read (a : Layout) (name : String) (log : Log) (field : Field) :
    field.read a name log = some (field.outcome a name log) :=
  Objects.get_iff.mp (access a name log field)

def throws : Field → Bool
  | .restricted _ => true
  | .ownName => false

def Abrupt (name : String) (field : Field) : Prop :=
  ∀ (a : Layout) (log : Log), ∃ key,
    field = .restricted key ∧
    Get invoke (realm a (.ordinary name) log) 6 field.key receiver 2
      (.typeError,realm a (.ordinary name) (log ++ [readEvent a key]))

theorem throws_iff (name : String) (field : Field) :
    throws field = true ↔ Abrupt name field := by
  constructor
  · intro h a log
    cases field with
    | restricted key => exact ⟨key,rfl,access ..⟩
    | ownName => cases h
  · intro success
    obtain ⟨k,rfl,_⟩ := success FunctionAccess.standard []
    rfl

def check (dynamic : Bool) (p : Program) :=
  p.admits && decide (p.dynamic = dynamic) && throws p.field

structure Verified (dynamic : Bool) (p : Program) : Prop where
  fresh : BoundInvocation.distinct (p.name :: p.frames.flatMap Frame.names) = true
  receiver : p.owner = p.name
  callee : p.target = p.name
  host : p.dynamic = dynamic
  leaf : Abrupt p.name p.field
  chain : Propagates p.name p.frames

theorem verified {dynamic : Bool} {p : Program} (ok : check dynamic p = true) :
    Verified dynamic p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨scope,owner,target,frames⟩ := Program.resolved ok.1.1
  exact ⟨scope,owner,target,of_decide_eq_true ok.1.2,(throws_iff ..).mp ok.2,frames⟩

end JsProof.Test262.StrictCaller
