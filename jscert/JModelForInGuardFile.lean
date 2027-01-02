import JModelForInNames
import Test262ForInGuard

/-!
Count own hits only after the method lookup. The other paths separate
nullish head completion from the function-returned object's traversal.
Both paths read the hoisted global cell through the binding operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInGuardFile
open Test262 Test262.ForInGuard
open ForOf.Lexical (Answer load globals)
open Completions (Scalar)
open GeneratorMeta (ascii)
open Values (Text)
open IsolatedRead
open AsyncMachine (Ends)

def counts (v : Triple Scalar) (qs : Triple Text) : Job (Triple Nat) :=
  (ForInNames.scan (world v) 8).bind fun pair =>
  (demand (Objects.get ForInOrder.inert pair.2 0 method (.object 0) 2)).bind fun
    | (.normal (.object 2),h) => (demand (h.node 0)).bind fun o =>
        .done (observations o pair.1 qs)
    | _ => .blocked "expected hasOwnProperty method"

theorem counts_eq (v : Triple Scalar) (qs : Triple Text) :
    extract (counts v qs) = ForInGuard.collect v qs := by
  rw [counts,link,ForInNames.scanned,ForInGuard.collect]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨ks,t⟩
  rw [demand_link]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨c,h⟩
  cases c with
  | normal val =>
    cases val with
    | object i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => exact demand_link (h.node 0) (fun o => .done (observations o ks qs))
          | succ => rfl
    | _ => rfl
  | _ => rfl

def bypass (what : Nullish) : Job (ForOf.Exit × Answer) :=
  (demand (head what.input)).bind fun exit =>
    match exit.finish with
    | .normal slot => (demand (load hoisted globals)).bind fun v => .done (.normal slot,v)
    | _ => .blocked "unfinished head transfer"

theorem bypass_eq (what : Nullish) : extract (bypass what) = skipped what := by
  cases what <;> rfl

def invoke (v : Scalar) : Job (Answer × Answer) :=
  (ForInNames.one (ascii "a") (.primitive v.datum)).bind fun prop =>
    let ref := hoisted.outerWrite (ForInScope.text prop)
    (demand (load ref globals)).bind fun
    | .normal current =>
      (demand (load (hoisted.outerWrite current) globals)).bind fun last => .done (.normal current,last)
    | _ => .blocked "uninitialized loop binding"

theorem invoke_eq (v : Scalar) : extract (invoke v) = invoked v := by
  rw [invoke,link,ForInNames.one_eq,copied]; rfl

def Evidence : ForInGuard.Program → Prop
  | .count v qs wanted => ∃ r, Ends (counts v qs) () r () ∧ valid r wanted = true
  | .empty what => Ends (bypass what) () (.normal (some .undef),.normal .undef) ()
  | .invoke v expected =>
    Ends (invoke v) () (.normal (ForInScope.text expected),.normal (ForInScope.text expected)) ()

theorem observed {p : ForInGuard.Program} : Evidence p ↔ Observed p := by
  constructor
  · cases p with
    | count v qs wanted =>
      rintro ⟨r,seen,valid⟩
      rw [trace,counts_eq] at seen
      exact .count seen valid
    | empty what =>
      rw [Evidence,trace,bypass_eq]
      exact Observed.empty
    | invoke v wanted =>
      rw [Evidence,trace,invoke_eq]
      exact Observed.invoke
  · intro ok
    cases ok with
    | count seen valid =>
      exact ⟨_,trace.mpr (by rw [counts_eq]; exact seen),valid⟩
    | empty seen => rw [Evidence,trace,bypass_eq]; exact seen
    | invoke seen => rw [Evidence,trace,invoke_eq]; exact seen

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    ForInGuard.Pass strict src ↔
      Accepted sys s ForInGuard.lex ForInGuard.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,observed.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,observed.mp d⟩⟩

end JsProof.JSCert.Registered.ForInGuardFile
