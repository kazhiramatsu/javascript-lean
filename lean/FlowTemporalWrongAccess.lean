import Test262TemporalWrong
import FlowTemporalNumericCall
import FlowFiniteSearch

/-!
Observe every field of the actual receiver, following its prototype
chain. The VM uses a finite bound computed from the current heap. This
is equivalent to the original existential fuel even in incomplete heaps.
All successful undefined reads are valid for any getter implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (checkAt checkAt_iff ReadsAt)

def access (i : ObjectId) (k : Part) : Code S Unit :=
  .read fun w => checkAt w.heap.nodes.length i k.key .undef

theorem access_iff : Runs sys (access i k) w () t ↔
    (∃ fuel, ReadsAt fuel w i k.key .undef) ∧ w = t := by
  rw [access,Runs.read_iff,checkAt_iff]
  constructor
  · exact fun ⟨lookup,eq⟩ => ⟨⟨_,lookup⟩,eq⟩
  · exact fun ⟨⟨_,lookup⟩,eq⟩ => ⟨fun call => Flow.FiniteSearch.get (lookup call),eq⟩

def read (i : ObjectId) : List Part → Code S Unit
  | [] => .done ()
  | k :: ks => seq (access i k) (read i ks)

theorem read_iff :
    Runs sys (read i fields) w () t ↔ Reads w i fields ∧ w = t := by
  induction fields with
  | nil =>
    exact ⟨(fun run => by cases run; exact ⟨.nil,rfl⟩),fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | cons k ks ih =>
    rw [read,seq_iff]
    constructor
    · rintro ⟨_,got,tail⟩
      obtain ⟨⟨_,observed⟩,rfl⟩ := access_iff.mp got
      obtain ⟨rest,eq⟩ := ih.mp tail
      exact ⟨.more observed rest,eq⟩
    · rintro ⟨got,eq⟩
      cases got with
      | more seen rest => exact ⟨_,access_iff.mpr ⟨⟨_,seen⟩,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

theorem seen (read : Reads w i fields) (inside : k ∈ fields) :
    ReadsAt w.heap.nodes.length w i k.key .undef := by
  induction read with
  | nil => cases inside
  | more head _ ih =>
    cases inside with
    | head => exact fun call => Flow.FiniteSearch.get (head call)
    | tail _ next => exact ih next

theorem read_step_iff {next : Code S Unit} :
    Runs sys (seq (read i fields) next) w () t ↔ Reads w i fields ∧ Runs sys next w () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,start,more⟩
    obtain ⟨steps,rfl⟩ := read_iff.mp start
    exact ⟨steps,more⟩
  · exact fun ⟨steps,more⟩ => ⟨_,read_iff.mpr ⟨steps,rfl⟩,more⟩

end JsProof.Test262.TemporalWrongComposition
