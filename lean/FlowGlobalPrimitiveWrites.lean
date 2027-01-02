import FlowGlobalPrimitiveBinding

/-!
Follow the actual assignment result through the chain and catch the
TypeError from a write through the saved alias. The two undefined
checks after the catch resolve the alias and the identifier separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

def typeOf (call : Hook) (x : Reserved) : Code Store Text :=
  (read call 0 x.key 1).bind fun
    | .primitive q => .done (kind q)
    | _ => .blocked "expected a primitive"

theorem typeOf_eq (fixed : Fixed x h 0) (call : Hook) :
    effect (typeOf call x) h = some (kind x.value,h) := by
  rw [typeOf,sequence,load fixed];rfl

def refused (call : Hook) (x : Reserved) (tag : Text) : Code Store Unit :=
  (assign call x 0 false (.primitive (.flag true))).bind fun _ =>
    (typeOf call x).bind fun seen => require (seen ≠ tag) (.done ())

theorem refused_iff {tag} :
    Trace (refused call x tag) (root x) () t ↔ kind x.value ≠ tag ∧ t = root x := by
  rw [Trace,store_trace,refused,store_continue (rejected (root_fixed x) ..),
    store_continue (typeOf_eq (root_fixed x) ..),finish_ok]

def removed (x : Reserved) (ans : Bool) : Code Store Unit :=
  (Flow.OrdinaryAccess.remove 0 x.key).bind fun out => require (out = .normal ans) (.done ())

theorem removed_iff {ans} :
    Trace (removed x ans) (root x) () t ↔ ans = false ∧ t = root x := by
  rw [Trace,store_trace,removed,store_bind,TryDeleteComposition.remove_eq,(root_fixed x).remove]
  dsimp only [Bind.bind,Option.bind]
  rw [finish_ok,Objects.Completion.normal.injEq,eq_comm (a:=false)]

def missing (call : Hook) (n : Nat) (tag : Text) : Code Store Unit :=
  (create .missing).bind fun _ =>
    (assign call .undef 0 false (num n)).bind fun _ =>
      (typeOf call .undef).bind fun seen =>
        require (seen = tag) <|
          (read call 0 Variable.missing.key 1).bind fun a =>
            (read call 0 GlobalPrimitive.Name.undef.key 1).bind fun b => require (a = b) (.done ())

theorem missing_iff {n tag} :
    Trace (missing call n tag) (root .undef) () t ↔ kind .undef = tag ∧ t = declare .undef .missing := by
  have fixed := declared_fixed .undef .missing false
  have get := trace_iff.mp (read_iff.mpr (GlobalPrimitive.initial_var .undef .missing false call))
  rw [Trace,store_trace,missing,store_prefix (created ..),store_continue (rejected fixed ..),
    store_continue (typeOf_eq fixed call),guard_ok,store_continue get,store_continue (load fixed call),
    finish_ok]
  exact and_congr_right fun _ => and_iff_right rfl

def chain (call : Hook) (n m : Nat) : Code Store Unit :=
  (create .fresh).bind fun _ =>
    (assign call .undef 0 false (num n)).bind fun
    | .normal v => (put call 0 Variable.fresh.key v 1).bind fun _ =>
      (read call 0 Variable.fresh.key 1).bind fun b => require (b = num m) (.done ())
    | _ => .blocked "unexpected abrupt chain"

theorem chain_iff {n m} :
    Trace (chain call n m) (root .undef) () t ↔
      num n = num m ∧ t = setVar .undef .fresh (num n) (declare .undef .fresh) := by
  have fixed := declared_fixed .undef .fresh false
  have saved := committed (GlobalPrimitive.chain (num n) .undef call).2 call
  rw [Trace,store_trace,chain,store_prefix (created ..),store_continue (rejected fixed false ..),ite_eq_right (by decide)]
  dsimp only
  rw [store_prefix saved.1,store_continue saved.2,finish_ok]

def alias (call : Hook) (n : Nat) : Code Store Unit :=
  (create .global).bind fun _ =>
    (put call 0 Variable.global.key (.object 0) 1).bind fun _ =>
      (read call 0 Variable.global.key 1).bind fun
      | .object i =>
        (assign call .undef i true (num n)).bind fun out =>
          require (out = .typeError) <|
          (read call 0 Variable.global.key 1).bind fun
          | .object j =>
            (read call j GlobalPrimitive.Name.undef.key 1).bind fun b =>
              require (b = .undef) (expect call (varKey "undefined") .undef)
          | _ => .blocked "lost alias"
      | _ => .blocked "expected the global object"

theorem alias_iff {n} :
    Trace (alias call n) (root .undef) () t ↔
      t = setVar .undef .global (.object 0) (declare .undef .global) := by
  obtain ⟨step,_,get⟩ := GlobalPrimitive.alias_strict (num n) .undef call
  obtain ⟨putOk,readOk⟩ := committed step call
  rw [Trace,store_trace,alias,store_prefix (created ..),store_prefix putOk,store_continue readOk]
  dsimp only
  rw [store_continue (rejected step.1 true ..),ite_eq_left rfl,require,ite_eq_left rfl,store_continue readOk]
  dsimp only
  rw [store_continue (load step.1 call),guard_ok]
  exact and_iff_right (by rfl) |>.trans (by rw [expected (key:=varKey "undefined") (v:=.undef) get,Option.some.injEq,eq_comm])

end JsProof.Test262.GlobalPrimitiveComposition
