import Test262LexicalInitAttempt
import ObjectResourceSuspend
import ObjectResourceUse
import Test262GeneratorMetaRealm

/-!
ECMA-262 draft §§9.1.1.1.5 and 14.7. Both loop forms use strict immutable bindings, including in a sloppy Script. Null registers no callable. The write error occurs after evaluating the RHS and preserves the initialized cell, independently of the enclosing chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingConstant
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open LexicalInit (Site Chain bind reserve initialized install through access)
def nullValue : V := .primitive .null

def records (a : Bool) : List Resources.Entry := if a then [.awaitOnly] else []

def registration (a : Bool) {S : Type} (ops : Resources.Lookup S) (h : Resources.State S) :
    Option (List Resources.Entry × Resources.State S) := do
  let (.normal entry,t) ← Resources.select ops (if a then .async else .sync) nullValue h | none
  return (entry.toList,t)

theorem registered (a : Bool) {S : Type} (ops : Resources.Lookup S) (h : Resources.State S) :
    registration a ops h = some (records a,h) := by cases a <;> rfl

def Cell (i : Site) (s : LexicalInit.Store) (parent : Chain) (strict : Bool)
    (depth : Nat) (rhs : V) : Prop :=
  let before := reserve i true s
  let after := initialized i true nullValue before
  let env := through depth (bind i true parent)
  install i nullValue before = some after ∧
    access strict env .read after = some (.ok nullValue,after) ∧
    access strict env (.write rhs) after = some (.error (.immutable i),after) ∧
    (LexicalInit.Fault.immutable i).kind = .typeError ∧
    ∀ j, i ≠ j → LexicalInit.lookup j after = LexicalInit.lookup j s

theorem cell (i s parent strict depth rhs) : Cell i s parent strict depth rhs :=
  ⟨(LexicalInit.once i true nullValue rhs s).1,
   LexicalInit.ready (LexicalInit.found ..) (LexicalInit.own ..) strict,
   LexicalInit.set_const (LexicalInit.found ..) (LexicalInit.own ..) strict rhs,rfl,
   fun _ ne => LexicalInit.outer_unchanged ne ..⟩

def cursor (a : Bool) (e : ObjectId) : Resources.Cursor :=
  ⟨records a,.error (.object e),false,false⟩

def resumed (e : ObjectId) : Resources.Cursor :=
  ⟨[],.error (.object e),false,true⟩

theorem wait_once (e : ObjectId) :
    Resources.next (cursor true e) = .wait (resumed e) ∧
    Resources.next (resumed e) = .done (.error (.object e)) :=
  Resources.exactly_one 0 _

theorem immediate (e : ObjectId) :
    Resources.next (cursor false e) = .done (.error (.object e)) := Resources.no_await _

end JsProof.Test262.UsingConstant
