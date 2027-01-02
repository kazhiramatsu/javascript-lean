import JSourceCallTreeOrder

/-!
Each call has its own closure, strict arguments object, and parameter
cell. The closure retains its source and the unmapped argument slots keep
the original values even when the body changes its parameter.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

variable {a b : T} {site : Site}

structure Record (s : T) (site : Site) : Prop where
  fn : Pipe.Body s (WithStmt.pointer site.fn) site.source
  contents : ArgObject.Contents s (site.activation + 1) site.inputs
  args : getKey ((getKey (s.atN 1) (index site.activation)).atN 0) (units Script.Global.arguments) =
    pair Immutable.fixed (ArgObject.addr (site.activation + 1))
  parameter : getKey ((getKey (s.atN 1) (index site.activation)).atN 0) GuardInput.key =
    pair (mode false) (.val site.output)

theorem Record.bound (h : Record a site) : Bound (a.atN 1) (index site.activation) := by
  apply Classical.byContradiction
  intro absentKey
  have eq := h.parameter
  rw [getKey_missing absentKey absent] at eq
  exact (by decide : "None" ≠ ",") (congrArg T.tag eq)

theorem Record.keep (h : Record a site) (prior : Pipeline.Prior a b) : Record b site := by
  have live : IsObj (getObj a (ArgObject.addr (site.activation+1))) :=
    ⟨_,_,_,h.contents,by simp [ArgObject.tag,units,T.ok],Script.Global.atom_clean _⟩
  refine ⟨h.fn.preserve prior.1,(prior.1 _ live).trans h.contents,?_,?_⟩
  · rw [prior.2 _ h.bound]
    exact h.args
  · rw [prior.2 _ h.bound]
    exact h.parameter

theorem Record.argument (h : Record a site) (hit : site.inputs[j]? = some y) :
    Property.readOwn a (ArgObject.addr (site.activation+1)) (.string (ByteIndex.digits j)) =
      some (.fresh y) :=
  h.contents.read.2.2.2 j y hit

theorem Record.length (h : Record a site) :
    Property.readOwn a (ArgObject.addr (site.activation+1)) (.string StringBox.name) =
      some (ArgObject.size site.inputs.length) :=
  h.contents.read.1

theorem Record.spelling (h : Record a site) :
    Nested.spelling (getObj a (WithStmt.pointer site.fn).val) = (Binding.origin site.source.text).val :=
  Nested.stored h.fn

def Recorded (s : T) (sites : List Site) := ∀ site ∈ sites, Record s site

theorem inherited {xs : List Site} (h : Recorded a xs) (prior : Pipeline.Prior a b) : Recorded b xs :=
  fun site mem => (h site mem).keep prior

theorem prior_trans {c : T} (first : Pipeline.Prior a b) (later : Later a b) (next : Pipeline.Prior b c) :
    Pipeline.Prior a c :=
  ⟨first.1.trans next.1,fun k live => (next.2 k (later.environment k live)).trans (first.2 k live)⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.Record.bound
#print axioms JsProof.JSCert.Source.CallTree.Record.keep
#print axioms JsProof.JSCert.Source.CallTree.Record.argument
#print axioms JsProof.JSCert.Source.CallTree.Record.length
#print axioms JsProof.JSCert.Source.CallTree.Record.spelling
#print axioms JsProof.JSCert.Source.CallTree.inherited
#print axioms JsProof.JSCert.Source.CallTree.prior_trans
