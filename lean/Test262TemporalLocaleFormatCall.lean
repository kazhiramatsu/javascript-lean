import Test262TemporalLocaleFormatArguments

/-!
Resolve the method and evaluate each argument vector before
checking the receiver brand. A result must satisfy the comparison for
the separately parsed formatter, or the primitive typeof assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

def invoke (env : Host) (w : World S) (a : Call) (f : Family) (id : ObjectId) (args : List V) :=
  enter w.slots (.require f) (.object id) args w.heap fun i _ heap => do
    let value ← w.internal i
    let plan ← a.request value.family
    return (.normal (text (format env plan value)),heap)

def Returned (strict : Bool) (e : Expected) (a : Call) (s : Text) : Prop :=
  match e with
  | .typed => StringCalls.typeName (.text s) = "string"
  | .reference _ => Bound strict a.result (text s) ∧ Bound strict "expected" (text s)

theorem returned (strict : Bool) (e : Expected) (a : Call) (s : Text) : Returned strict e a s := by
  cases e with
  | typed => rfl
  | reference _ => exact ⟨TemporalStringPrecision.bound _ _ _,TemporalStringPrecision.bound _ _ _⟩

structure Applied (strict : Bool) (env : Host) (r : Realm) (v : Payload) (i : ObjectId)
    (c : Calendar) (e : Expected) (w : World S) (a : Call) (t : World S) : Prop where
  method : ∀ op, Get op w.heap i (key "toLocaleString") (.object i) 2 (.normal (.object r.fn),w.heap)
  callable : r.calls r.fn = true
  receiver : Saved r t v i
  formatted : ∃ args q s, Prepare r w a.locale a.bag args t ∧
    a.request v.family = some q ∧ LocaleFormat.compatible env v.family c q ∧
    invoke env t a v.family i args = some (.normal (text s),t.heap) ∧
    printed env e v s ∧ Returned strict e a s

theorem call (strict : Bool) (env : Host) (ready : Live r v.family w) (saved : Saved r w v i)
    (ok : a.ok v c e = true) :
    ∃ t, Applied strict env r v i c e w a t ∧ w.extendsHeap t := by
  obtain ⟨q,select,cal,same⟩ := request env ok
  obtain ⟨args,t,prep,ext⟩ := prepare ready a.locale a.bag
  have kept := saved.keep ext
  obtain ⟨_,_,_,_,node⟩ := saved.ready
  obtain ⟨_,proto,field⟩ := ready.method
  refine ⟨t,⟨fun _ => ⟨_,Search.parent node rfl rfl (.own proto field),Objects.Read.data⟩,
    ready.callable,kept,⟨args,q,format env q v,prep,select,cal,?_,agreement env same,returned ..⟩⟩,ext⟩
  rw [invoke,accepted kept.ready.branded,kept.content]
  change (a.request v.family).bind _ = _
  rw [select]
  rfl

inductive Run (strict : Bool) (env : Host) (r : Realm) (v : Payload)
    (i : ObjectId) (c : Calendar) (e : Expected) : World S → List Call → World S → Prop where
  | nil {w : World S} : Run strict env r v i c e w [] w
  | cons {w m t : World S} {a : Call} {xs : List Call} : Applied strict env r v i c e w a m →
      Run strict env r v i c e m xs t → Run strict env r v i c e w (a::xs) t

theorem run (strict : Bool) (env : Host) (ready : Live r v.family w) (saved : Saved r w v i)
    {xs : List Call} (ok : xs.all (Call.ok v c e) = true) :
    ∃ t, Run strict env r v i c e w xs t ∧ Saved r t v i ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.nil,saved,World.unchanged _⟩
  | cons a xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨m,applied,grow⟩ := call strict env ready saved one
    obtain ⟨t,tail,kept,more⟩ := ih (ready.keep grow) applied.receiver rest
    exact ⟨t,.cons applied tail,kept,World.append grow more⟩

end JsProof.Test262.TemporalLocaleFormat
