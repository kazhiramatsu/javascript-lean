import JModelArrayLiteralBrand

/-! A property path may pass through several nested arrays. Each step
does a fresh brand check and uses the new receiver for ordinary Get. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Objects.Arrays (Factory Contents Slots)
open Test262.LiteralScripts (Realm V Expression Base Statement factory)
open Test262.SearchScripts.SearchFlow (Code)
variable {h t : Realm} {i : ObjectId} {es : Contents} {ys : Slots}

open Flow.Linear (insist runs_iff)
open Flow.Linear.Gate (allowed)
open Test262.ArrayScripts.ArrayFlow (expression expression_effect)
open Test262.SearchScripts.SearchFlow (value value_effect)

def walk (v : V) : List Key → Code V
  | [] => .done v
  | k::tail =>
    match v with
    | .object id => .read fun h => insist (ArrayScripts.isArray h id)
        ((value id k).bind fun x => walk x tail)
    | _ => .blocked "primitive array path"

theorem walk_effect (v ks h) : effect (walk v ks) h = LiteralScripts.follow h v ks := by
  induction ks generalizing h v with
  | nil => rfl
  | cons key tail ih =>
    cases v with
    | object id =>
      rw [walk,effect,LiteralScripts.follow]
      apply allowed
      intro _
      apply receiving (value_effect id key h)
      exact fun v t => ih v t
    | _ => rfl

theorem walked {v x : V} {ks : List Key} : Runs machine (walk v ks) h x t ↔
    LiteralScripts.Chain h v ks x t := by
  rw [runs_iff,walk_effect,LiteralScripts.follow_iff]

def expr : Expression → Code V
  | .constant x => .done (.primitive x)
  | .path b ks => .read fun h => fetch (b.eval h) fun x => walk x ks
  | .typeOf name => expression (.typeof (.atom (.localRef name)))
  | .instanceOf name => expression (.instance (.atom (.localRef name)))
  | .owns name k => .read fun h => fetch (ArrayScripts.lookup h name) fun
    | .object id => insist (ArrayScripts.isArray h id) <|
        fetch (h.node id) fun obj => .done (.primitive (.flag (obj.own k).isSome))
    | _ => .blocked "primitive own-property base"

theorem expr_effect (e h) : effect (expr e) h = Expression.eval h e := by
  cases e with
  | constant => rfl
  | typeOf name => exact expression_effect (.typeof (.atom (.localRef name))) h
  | instanceOf name => exact expression_effect (.instance (.atom (.localRef name))) h
  | path b ks =>
    rw [expr,effect,Expression.eval]
    exact Reads.visit fun x => walk_effect x ks h
  | owns name k =>
    rw [expr,effect,Expression.eval]
    apply Reads.visit
    intro x
    cases x with
    | object id =>
      apply allowed
      intro _
      apply Reads.visit
      intro
      rfl
    | _ => rfl

theorem observed {v : V} {b : Base} {ks : List Key} :
    Runs machine (expr (.path b ks)) h v t ↔
    ∃ first, b.eval h = some first ∧ Runs machine (walk first ks) h v t := by
  rw [runs_iff,expr_effect,LiteralScripts.path_iff]
  exact ⟨fun ⟨_,start,reads⟩ => ⟨_,start,walked.mpr reads⟩,
    fun ⟨_,start,reads⟩ => ⟨_,start,walked.mp reads⟩⟩

end JsProof.JSCert.Registered.ArrayLiteralVM
