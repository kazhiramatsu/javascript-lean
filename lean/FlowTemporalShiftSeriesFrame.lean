import FlowTemporalShiftSeriesRun

/-!
Count allocations from source syntax. Inline declarations and record arguments
allocate even before method entry. The signed copy exists only for subtraction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

variable {n k' : Nat} {ks : List Part}

structure Frame (w t : World S) (n : Nat) : Prop where
  extendsHeap : w.extendsHeap t
  size : t.heap.nodes.length = w.heap.nodes.length + n
  symbol : t.symbol = w.symbol

theorem stationary (w : World S) : Frame w w 0 := ⟨World.unchanged _,rfl,rfl⟩

theorem combine (one : Frame w t n) (two : Frame t u k') : Frame w u (n + k') := by
  exact ⟨World.append one.extendsHeap two.extendsHeap,
    by rw [two.size,one.size,Nat.add_assoc],two.symbol.trans one.symbol⟩

theorem preparation_frame (prepared : Prepared m xs ks w t i) : Frame w t 1 := by
  obtain ⟨_,rfl,rfl⟩ := prepared.made
  refine ⟨prepared.extension,?_,rfl⟩
  simp only [World.push,Heap.allocate,List.length_append,List.length_singleton]

theorem allocation_frame (made : Make r w x i t) : i = w.heap.nodes.length ∧ Frame w t 1 := by
  have eq := made.result
  rw [World.create,made.created.1] at eq
  cases eq
  refine ⟨rfl,made.created.2.2.2.2.2.2,?_,rfl⟩
  simp only [World.push,Heap.allocate,List.length_append,List.length_singleton]

def preparedCount : Init → Nat
  | .fields .. => 1
  | _ => 0

theorem input_frame (ok : InputStep m w a x t) : Frame w t (preparedCount a) := by
  cases ok with
  | direct | span => exact stationary w
  | civil _ prepared _ | duration prepared _ => exact preparation_frame prepared

theorem created_frame (made : Created strict m w a x i t) :
    i = w.heap.nodes.length + preparedCount a ∧ Frame w t (preparedCount a + 1) := by
  obtain ⟨_,given,output⟩ := made.arguments
  have before := input_frame given
  have after := allocation_frame output
  exact ⟨after.1.trans before.size,combine before after.2⟩

def baseCount : Base → Nat
  | .variableRef .. => 0
  | .inlineValue init => preparedCount init + 1

theorem base_frame (read : ValueOf strict m w e loc b x i t) : Frame w t (baseCount b) := by
  cases read with
  | localRef => exact stationary _
  | inlineValue made => exact (created_frame made).2

def argCount : Operand → Nat
  | .object base => baseCount base
  | .span .. => 0
  | .record .. => 1

theorem argument_frame (given : ArgumentStep strict m w e loc arg val d t) :
    Frame w t (argCount arg) := by
  cases given with
  | branded read _ => exact base_frame read
  | text => exact stationary _
  | ordinary prepared _ => exact preparation_frame prepared

def copies (sub : Bool) := if sub then 2 else 1

theorem conversion_frame (h : Converted r sub w d t) : Frame w t (copies sub) := by
  obtain ⟨i,u,first,second⟩ := h
  have one := (allocation_frame (r := r) (x := .duration d)
    (w := w) (i := i) (t := u) ⟨first.created,first.state⟩).2
  cases sub with
  | false =>
    have eq : t = u := second
    exact eq.symm ▸ one
  | true =>
    obtain ⟨j,made⟩ := second
    exact combine one (allocation_frame (r := r) (x := .duration (negateDuration d))
      (w := u) (t := t) (i := j) ⟨made.created,made.state⟩).2

def beforeResult (q : Query) :=
  baseCount q.call.receiver + argCount q.call.arg + copies q.call.sub

theorem call_frame (h : Invoked strict m f e loc q w z) :
    Frame w z (beforeResult q + 1) ∧ ∃ y,
      Stored m.base z (w.heap.nodes.length + beforeResult q) y ∧
      TemporalHelpers.Matches y q.fn q.expected := by
  obtain ⟨_,_,_,_,_,_,_,_,_,call⟩ := h
  have before := combine (combine (base_frame call.receiver) (argument_frame call.argument))
    (conversion_frame call.conversion)
  have out := allocation_frame call.create
  exact ⟨combine before out.2,_,(out.1.trans before.size) ▸ call.output,call.result.fields⟩

end JsProof.Test262.TemporalShiftSeriesComposition
