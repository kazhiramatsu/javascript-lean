import FlowTemporalIncrementRead
import FlowTemporalOptionsConvert
import FlowTemporalInvalidThrow
import FlowTemporalPath

/-!
Separate method resolution and receiver validation from the conversion
of a second operand. Only difference calls allocate a converted value.
The allowed option prefix and the untouched suffix together must agree
with the method's read order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


open TemporalInvalidComposition (member prior prior_preserves)

def resolve (strict : Bool) (global : Object) (r : Realm) (p : TemporalIncrement.Program)
    (i : ObjectId) : Code S Unit :=
  seq (TemporalWorld.path strict global r.root r.fn p.site.target)
    (seq (ensure (r.calls r.fn)) (member r p.site i))

theorem resolve_iff :
    Runs sys (resolve strict global r p i) w () t ↔
    (TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧
      r.calls r.fn = true ∧ TemporalInvalid.MemberLookup r p.site w i) ∧ w = t := by
  rw [resolve,test TemporalWorld.path_iff,test ensure_iff,member,TemporalWorld.checkAt_iff]
  exact ⟨fun ⟨a,b,c,eq⟩ => ⟨⟨a,b,c⟩,eq⟩,fun ⟨⟨a,b,c⟩,eq⟩ => ⟨a,b,c,eq⟩⟩

def convert (r : Realm) (p : TemporalIncrement.Program) (ids : Ids) : Code S Unit :=
  if p.kind = .difference then prior r ids.other false else .done ()

theorem convert_iff :
    Runs sys (convert r p ids) w () t ↔ Convert r p ids w t := by
  rw [convert,Convert]
  by_cases diff : p.kind = .difference
  · rw [ite_eq_left diff,ite_eq_left diff,TemporalOptionsComposition.prior_iff]
  · rw [ite_eq_right diff,ite_eq_right diff,Runs.done_iff]
    exact ⟨And.right,fun e => ⟨rfl,e⟩⟩

theorem convert_frame (got : Convert r p ids w t) : w.extendsHeap t := by
  unfold Convert at got
  split at got
  · exact prior_preserves got
  · cases got
    exact World.unchanged _

def order (p : TemporalIncrement.Program) : Code S Unit :=
  ensure (decide (Options.readOrder p.kind p.site.family =
    some (p.reads.map Options.Step.get ++ p.rest)))

theorem order_iff :
    Runs sys (order p) w () t ↔
    Options.readOrder p.kind p.site.family = some (p.reads.map Options.Step.get ++ p.rest) ∧ w = t := by
  rw [order,ensure_iff,decide_eq_true_eq]

end JsProof.Test262.TemporalIncrementComposition
