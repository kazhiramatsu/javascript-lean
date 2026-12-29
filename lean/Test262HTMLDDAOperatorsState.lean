import ObjectHTMLDDAOperators
import ObjectGlobalBindingRules
import Test262IntrinsicTypeRules

/-! Isolate host capabilities from JavaScript input. The fresh
ordinary Script global publishes $262 and Object. Its mutable var
properties use the standard global environment rules in both modes.
The immutable roots are the sole permitted chains of property reads. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAOperators
open Objects TopLevel
open GeneratorMeta (V key str flag guarded)

def slot : ObjectId := 0
def hostId : ObjectId := 1
def ctor : ObjectId := 2
def sameId : ObjectId := 3

def host : Object := {extensible := false, properties :=
  [(key "IsHTMLDDA",.data (.object slot) false true false)]}

def objectFunction : Object := {properties :=
  [(key "is",.data (.object sameId) true false true)]}

def initial : Env := {target := {properties :=
  [(key "$262",.data (.object hostId) false false false),
   (key "Object",.data (.object ctor) true false true)]}}

def heap (g : Env) : Heap Unit := ⟨[{},host,objectFunction,{},g.target],()⟩

def own (o : Object) (name : String) : Option V := do
  let .data v _ _ _ ← o.own (key name) | none
  return v

def publication (g : Env) (method : Bool) : Option V := do
  if method then
    guard (decide (own g.target "Object" = some (.object ctor)))
    own objectFunction "is"
  else
    guard (decide (own g.target "$262" = some (.object hostId)))
    own host "IsHTMLDDA"

def Published (g : Env) (method : Bool) (v : V) :=
  let id := if method then ctor else hostId
  let name := if method then "Object" else "$262"
  let prop := if method then "is" else "IsHTMLDDA"
  ∀ call : Calls Unit,
    Get call (heap g) 4 (key name) (.object 4) 1 (.normal (.object id),heap g) ∧
    Get call (heap g) id (key prop) (.object id) 1 (.normal v,heap g)

theorem published {g method v} (ok : publication g method = some v) : Published g method v := by
  unfold publication at ok
  split at ok
  next yes =>
    subst method
    obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
    have found := of_decide_eq_true (guarded hit)
    unfold own at found
    obtain ⟨_,ownHit,tail⟩ := Assign.bind_some_iff.mp found
    split at tail
    next =>
      cases tail;cases eq
      intro call
      exact ⟨⟨_,.own (show (heap g).node 4 = some g.target from rfl) ownHit,.data⟩,
        get_iff.mpr rfl⟩
    · cases tail
  next no =>
    have eq := Bool.eq_false_iff.mpr no
    subst method
    obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
    have found := of_decide_eq_true (guarded hit)
    unfold own at found
    obtain ⟨_,ownHit,tail⟩ := Assign.bind_some_iff.mp found
    split at tail
    next =>
      cases tail;cases eq
      intro call
      exact ⟨⟨_,.own (show (heap g).node 4 = some g.target from rfl) ownHit,.data⟩,
        get_iff.mpr rfl⟩
    · cases tail

def callable (i : ObjectId) := i == slot || i == ctor || i == sameId

def typeOf (x : V) : V :=
  if HTMLDDA.tagged slot x then str (HTMLDDA.typeName slot x "function")
  else IntrinsicType.typeOf callable x

theorem tagged_callable : callable slot = true ∧
    typeOf (.object slot) = str "undefined" ∧
    IntrinsicType.typeOf callable (.object slot) = str "function" := ⟨rfl,rfl,rfl⟩

theorem modes (g : Env) (k : Key) (v : V) (strict : Bool) :
    g.declare (.script strict) k .variable = g.declare (.script false) k .variable ∧
    g.read (.script strict) k = g.read (.script false) k ∧
    g.assign (.script strict) k v = g.assign (.script false) k v := by
  unfold Env.declare Env.read Env.assign
  cases find k g.locals with
  | some c =>
    obtain ⟨_|v,_|_⟩ := c <;> exact ⟨rfl,rfl,rfl⟩
  | none =>
    cases g.target.own k with
    | none => exact ⟨rfl,rfl,rfl⟩
    | some d =>
      cases d with
      | accessor => exact ⟨rfl,rfl,rfl⟩
      | data _ w e c => cases w <;> cases e <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

inductive Atom where
  | literal (p : Values.Datum)
  | brand
  | name (x : String)
  deriving Repr, Lean.ToExpr

def read (g : Env) : Atom → Option V
  | .literal p => some (.primitive p)
  | .brand => publication g false
  | .name x => g.read (.script false) (key x)

inductive Read (g : Env) : Atom → V → Prop where
  | literal : Read g (.literal p) (.primitive p)
  | brand : Published g false v → Read g .brand v
  | name : (∀ strict, g.read (.script strict) (key x) = some v) → Read g (.name x) v

theorem resolved {g a v} (ok : read g a = some v) : Read g a v := by
  cases a with
  | literal p => cases ok; exact .literal
  | brand => exact .brand (published ok)
  | name x =>
    apply Read.name
    intro strict
    rw [(modes g (key x) v strict).2.1]
    exact ok

end JsProof.Test262.HTMLDDAOperators
