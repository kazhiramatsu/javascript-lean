import FlowGlobalVisibilityBinding
import FlowLinearIsolate

/-!
Build the descriptor table in the same order as the existing
realm projection. The optional parameterless function is read from
the new binding. Direct eval reads the intrinsic and the precise
assembled source after publishing it through ordinary Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

def install (ids : Addresses) (k : Text) : Code Object Unit :=
  match identify k with
  | none => .done ()
  | some site => Flow.Linear.modify fun o : Object => o.put (.string k) (site.descriptor ids)

def table (ids : Addresses) : List Text → Code Object Unit
  | [] => .done ()
  | k::ks => (table ids ks).bind fun _ => install ids k

theorem table_eq (ids tests) :
    store (table ids tests) {} = some (GlobalVisibility.table ids tests) := by
  induction tests with
  | nil => rfl
  | cons k ks ih =>
    rw [table,store_prefix ih,install,GlobalVisibility.table]
    cases identify k <;> rfl

def realm (p : Script) (ids : Addresses) : Code Store Unit :=
  (isolate ({} : Object) (table ids (ascii "eval"::p.tests))).bind fun result =>
    .write (ObjectAt result.2) (.done ())

theorem realm_eq (p ids h) :
    store (realm p ids) h = some (ObjectAt (GlobalVisibility.Program.realm p ids)) := by
  rw [realm,store_bind,isolate_eq,store_effect,table_eq];rfl

def define (k : Key) (d : Objects.Descriptor) : Code Store Unit :=
  .read fun h => fetch (h.node 0) fun o =>
    .write (h.setNode 0 (o.put k d)) (.done ())

theorem define_eq (g k d) : store (define k d) (ObjectAt g) = some (ObjectAt (g.put k d)) := rfl

def expect (call : Hook) (k : Key) (v : V) : Code Store Unit :=
  (read call 0 k 1).bind fun seen => require (seen = v) (.done ())

theorem expected {key : Key} {v}
    (ok : Objects.Get call h 0 key (.object 0) 1 (.normal v,t)) :
    store (expect call key v) h = some t := by
  rw [expect,store_continue (trace_iff.mp (read_iff.mpr ok)),require,ite_eq_left rfl];rfl

def enter (call : Hook) (ids : Addresses) (fn : ObjectId) : GlobalVisibility.Frame → Code Store Unit
  | .script => .done ()
  | .called =>
    (define (varKey "test") (.data (.object fn) true true false)).bind fun _ =>
      expect call (varKey "test") (.object fn)
  | .direct src =>
    (define (varKey "evalStr") (Objects.TopLevel.varProperty .undef)).bind fun _ =>
      (put call 0 (varKey "evalStr") (.primitive (.text src)) 1).bind fun _ =>
        (expect call (varKey "eval") (.object (ids (.intrinsic "eval")))).bind fun _ =>
          expect call (varKey "evalStr") (.primitive (.text src))

theorem enter_eq {f : GlobalVisibility.Frame} {o : Object}
    (ok : Setup f strict ids o fn) (call : Hook) :
    store (enter call ids fn f) (ObjectAt o) = some (ObjectAt (GlobalVisibility.Frame.enter o fn f)) := by
  cases f with
  | script => rfl
  | called =>
    rw [enter,store_prefix (define_eq ..)]
    exact expected (ok.2.2.2 call)
  | direct src =>
    obtain ⟨assigned,eval,argument⟩ := ok.2.2 call
    rw [enter,store_prefix (define_eq ..),store_prefix (store_trace.mp (put_iff.mpr assigned)),
      store_prefix (expected eval)]
    exact expected argument

end JsProof.Test262.GlobalVisibilityComposition
