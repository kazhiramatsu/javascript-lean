import Test262TemporalShorthandHour

/-!
The method constructs its own option object with a null prototype.
For every abstract call handler the lookup of each missing property
ends on that object. The single present unit also comes from it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

def Shape.field : Shape → Field
  | .total => .unit
  | _ => .smallestUnit

def Shape.kind : Shape → Options.Kind
  | .total => .total
  | _ => .round

def argument : V := .primitive (.text hour)

def Shape.bag (q : Shape) : Bag := .literal [(q.field,argument)]

def Shape.options (q : Shape) : Object :=
  ({} : Object).put (fieldKey q.field) (TemporalPrecision.prop argument)

theorem createdData (q : Shape) :
    Properties.Applied {} (fieldKey q.field)
      {value := some argument, writable := some true, configurable := some true, enumerable := some true}
      q.options ∧ q.options.prototype = none :=
  ⟨Properties.define_iff.mp rfl,rfl⟩

inductive Ordered (w : World S) (i : ObjectId) (b : Bag) : List Options.Step → Prop where
  | validated {f : Field} {g : Group} : Seen w i b f →
      b.lookup f = argument → Options.unitName hour = some .hour → g.contains .hour = true →
      Ordered w i b [.get f,.validate f g]
  | skip {f : Field} {rest} : Seen w i b f → b.lookup f = .undef →
      Ordered w i b rest → Ordered w i b (.get f :: rest)

variable {S : Type} {w : World S} {q : Shape} {p : Point} {r : Result} {i : ObjectId}

def Observed (q : Shape) (p : Point) (w : World S) (i : ObjectId) :=
  ∃ steps, Options.readOrder q.kind p.payload.family = some steps ∧ Ordered w i q.bag steps

theorem absent {f : Field} (node : w.heap.node i = some q.options)
    (miss : q.options.own (fieldKey f) = none) (noneSeen : q.bag.lookup f = .undef) :
    Seen w i q.bag f := by
  intro calls
  rw [noneSeen]
  exact ⟨_,Search.missing node miss rfl,Objects.Read.absent⟩

theorem last (node : w.heap.node i = some q.options) : Seen w i q.bag q.field := by
  intro calls
  have hit : q.bag.lookup q.field = argument := by cases q <;> rfl
  rw [hit]
  exact ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩

theorem observed (a : Answer q p r) (node : w.heap.node i = some q.options) :
    Observed q p w i := by
  cases a with
  | round h =>
    obtain ⟨g,u,order,name,contains,_⟩ := h.chosen
    have hourName : Options.unitName hour = some .hour := by rfl
    rw [hourName] at name
    cases name
    have reads := TemporalRoundUnits.isolated (x := hour) node
    exact ⟨_,order,.skip reads.increment rfl (.skip reads.mode rfl
      (.validated reads.unit rfl rfl contains))⟩
  | duration =>
    refine ⟨[.get .largestUnit,.get .relativeTo,.get .roundingIncrement,
      .get .roundingMode,.get .smallestUnit,.validate .smallestUnit .all],rfl,?_⟩
    repeat' first
      | exact .validated (last node) rfl rfl rfl
      | refine .skip (absent node rfl rfl) rfl ?_
  | total =>
    exact ⟨[.get .relativeTo,.get .unit,.validate .unit .all],rfl,
      .skip (absent node rfl rfl) rfl (.validated (last node) rfl rfl rfl)⟩

end JsProof.Test262.TemporalShorthand
