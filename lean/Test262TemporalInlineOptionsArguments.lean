import Test262TemporalInlineOptionsReads

/-!
Resolve the inherited method on the receiver before evaluating any argument.
Duration.compare allocates both literals before it reads the first one.
Construction and conversion preserve all previously allocated objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}

structure Context (r : Realm) (s : Subject) (i : ObjectId) (w : World S) : Prop where
  global : Live r s.site w
  clean : Clean r w
  subject : Slot r w i s.initial

theorem Context.keep (env : Context r s i w) (e : w.extendsHeap t) : Context r s i t :=
  ⟨env.global.preserved e,env.clean.preserved e,env.subject.later e⟩

def Resolved (r : Realm) (s : Subject) (i : ObjectId) (w : World S) :=
  s.site.op.proto = true → TemporalInvalid.MemberLookup r s.site w i ∧
    ∀ (t : World S), w.extendsHeap t → ∀ args, TemporalInvalid.Enters s.site t i args

theorem resolved (env : Context r s i w) : Resolved r s i w := by
  intro proto
  have ready : Ready r w s.site.family i := by
    have slot := env.subject
    cases s with
    | factory | compare => cases proto
    | member =>
      obtain ⟨_,_,_,ok⟩ := slot
      exact ok
  exact ⟨ready.method env.global proto,
    fun _ later args => TemporalInvalid.enters (ready.preserved later) args⟩

inductive Inputs (r : Realm) (func : ObjectId) (form : Form) (w : World S) (i k : ObjectId) :
    Subject → Arguments → World S → Prop where
  | factory {f : Family} {xs : Bag} {j : ObjectId} {u t : World S} :
    TemporalTypes.Made r w xs j u → Supplied r func form u k t → Stored r xs j t →
    TemporalTypes.Access t j xs (order false f) .proceed →
    Inputs r func form w i k (.factory f) (.literal xs) t
  | method {x : Input} {op : TemporalInvalid.Op} {xs : Bag} {src : TemporalDefault.Source}
    {j l : ObjectId} {u v t : World S} :
    source x op xs = some src → TemporalTypes.Made r w xs j u → Supplied r func form u k v →
    TemporalDefault.Prepared r v i j src none l t →
    Inputs r func form w i k (.member x op) (.literal xs) t
  | utc {x : Input} {d : Date} {t : Time} {u : World S} :
    Supplied r func form w k u → u.internal i = some (.dateTime d t) →
    Inputs r func form w i k (.member x .toZonedDateTime) .utc u
  | compare {a b : Bag} {u v y z t : World S} {j l : ObjectId} :
    TemporalTypes.Made r w a j u → TemporalTypes.Made r u b l v → Supplied r func form v k y →
    TemporalTypes.ToDuration r y a j false z → TemporalTypes.ToDuration r z b l false t →
    Inputs r func form w i k .compare (.durations a b) t

structure Prepared (r : Realm) (func : ObjectId) (form : Form) (w : World S)
    (i k : ObjectId) (s : Subject) (a : Arguments) (t : World S) : Prop where
  inputs : Inputs r func form w i k s a t
  options : Settings t k s
  retains : t.heap.node k = some (object r func form)
  fresh : w.heap.node k = none
  later : w.extendsHeap t

end JsProof.Test262.TemporalInlineOptions
