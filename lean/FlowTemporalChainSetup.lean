import FlowTemporalChainLiteral
import FlowTemporalChainTail

/-!
The lexical trace and global declarations act only on Env. Place
them between the table literal and Object.entries. The read of cases
therefore resolves to the table just constructed. No table operation
is permitted to change a preexisting heap cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (scope names table Bag Stored)
open TemporalMoveComposition (declarations)
variable {exactSlots : Bool}

def Header (strict : Bool) (ctx : TemporalChain.Program) (i : ObjectId) (e : Env) : Prop :=
  Lexical strict ctx.params i (scope ctx.params i) ∧
  TemporalPlans.Trace (declarations strict .variable (names ctx.changes)) (scope ctx.params i) () e ∧
  Flow.Counter.Trace (Flow.Counter.see strict (key "cases") (.object i)) e () e ∧
  Flow.Counter.Trace (Flow.Counter.see strict (key "calendar") (str ctx.params.system.name)) e () e

theorem header_iff :
    Header strict ctx i e ↔ TemporalChain.Initialize strict ctx.params i (scope ctx.params i) ∧
      TemporalChain.Declare strict (scope ctx.params i) (names ctx.changes) e ∧
      e.read (.script strict) (key "cases") = some (.object i) ∧
      e.read (.script strict) (key "calendar") = some (str ctx.params.system.name) := by
  rw [Header,lexical_iff,declare_iff,Flow.Counter.see_iff,Flow.Counter.see_iff,
    and_iff_left rfl,and_iff_left rfl]

def setup (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (i id : ObjectId) (extra : Option ObjectId) (e : Env) (exactSlots : Bool) : Plan S :=
  capture fun w _ =>
    after (seq (literal r ctx i id extra) <|
      before (fun _ _ => Header strict ctx i e) <| entries r i id extra exactSlots)
      fun t _ => t.heap.node i = some (table r id extra) ∧ Bag r ctx.params ctx.first id t ∧
        Stored r ctx.params t ctx.other extra ∧ w.extendsHeap t

theorem setup_iff :
    Pass (setup strict r ctx i id extra e exactSlots) w a t b ↔
      Pass (input r ctx i id extra exactSlots) w a t b ∧ Header strict ctx i e := by
  rw [setup,capture_iff,after_iff,seq_iff,input,capture_iff,after_iff,seq_iff]
  constructor
  · rintro ⟨⟨u,l,made,run⟩,post⟩
    obtain ⟨start,rest⟩ := before_iff.mp run
    exact ⟨⟨⟨u,l,made,rest⟩,post⟩,start⟩
  · rintro ⟨⟨⟨u,l,made,rest⟩,post⟩,start⟩
    exact ⟨⟨u,l,made,before_iff.mpr ⟨start,rest⟩⟩,post⟩

def bindings (strict : Bool) (ctx : TemporalChain.Program) (i : ObjectId) :=
  TemporalDistanceComposition.bindings strict .variable (scope ctx.params i) (names ctx.changes)

theorem header_image (h : Header strict ctx i e) : bindings strict ctx i = some e :=
  TemporalDistanceComposition.bindings_iff.mp h.2.1

theorem header_exact (strict : Bool) (i : ObjectId)
    (unique : TemporalDay.unique (names ctx.changes)) :
    ∃ e, Header strict ctx i e ∧ TemporalChain.Vars (names ctx.changes) e ∧
      e.locals = (scope ctx.params i).locals := by
  obtain ⟨e,hoist,vars,locs,_⟩ := TemporalChain.declare strict unique rfl
    (TemporalChain.free ctx.changes ctx.params i)
  refine ⟨e,header_iff.mpr ⟨TemporalChain.initialized ..,hoist,?_,?_⟩,vars,locs⟩
  · simp only [Env.read,locs]; rfl
  · simp only [Env.read,locs]; rfl

end JsProof.Test262.TemporalChainComposition
