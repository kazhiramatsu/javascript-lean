import FlowTemporalChainEvents

/-!
Create the first input bag and the optional second bag. Build
the two-level object literal, then enumerate that same table and
check that the retained bags are available for the loop.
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

open TemporalChain (table Extra Stored Input Bag)
open TemporalMerge (origin)

def extraBag (r : TemporalMerge.Realm) (p : Params) :
    Option Fields → Option ObjectId → Plan S
  | none,none => skip
  | some f,some h => prepare r.base (origin p f) h
  | _,_ => abort

theorem extra_iff :
    Pass (extraBag r p other extra) w a t b ↔ Extra r p w other extra t ∧ b = a := by
  constructor
  · intro h
    cases other <;> cases extra
    · obtain ⟨rfl,rfl⟩ := skip_iff.mp h
      exact ⟨.none,rfl⟩
    · exact False.elim (abort_iff.mp h)
    · exact False.elim (abort_iff.mp h)
    · obtain ⟨made,eq⟩ := prepare_iff.mp h
      exact ⟨.some made,eq⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | none => exact skip_iff.mpr ⟨rfl,rfl⟩
    | some made => exact prepare_iff.mpr ⟨made,rfl⟩

def literal (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (i id : ObjectId) (extra : Option ObjectId) : Plan S :=
  seq (prepare r.base (origin ctx.params ctx.first) id) <|
    seq (extraBag r ctx.params ctx.other extra) (push (table r id extra) i)

theorem literal_iff :
    Pass (literal r ctx i id extra) w a t b ↔
    (∃ v u, TemporalMerge.Prepared r.base w (origin ctx.params ctx.first) id v ∧
      Extra r ctx.params v ctx.other extra u ∧ i = u.heap.nodes.length ∧
      t = u.push (table r id extra) none) ∧ b = a := by
  rw [literal,seq_iff]
  constructor
  · rintro ⟨v,l,first,tail⟩
    obtain ⟨bag,rfl⟩ := prepare_iff.mp first
    obtain ⟨u,h,second,last⟩ := seq_iff.mp tail
    obtain ⟨added,rfl⟩ := extra_iff.mp second
    obtain ⟨idx,made,rfl⟩ := push_iff.mp last
    exact ⟨⟨_,_,bag,added,idx,made⟩,rfl⟩
  · rintro ⟨⟨_,_,bag,added,idx,made⟩,rfl⟩
    exact ⟨_,_,prepare_iff.mpr ⟨bag,rfl⟩,seq_iff.mpr ⟨_,_,extra_iff.mpr ⟨added,rfl⟩,
      push_iff.mpr ⟨idx,made,rfl⟩⟩⟩

theorem table_node (ok : Pass (literal r ctx i id extra) w a t b) :
    t.heap.node i = some (table r id extra) := by
  obtain ⟨⟨_,u,_,_,rfl,rfl⟩,_⟩ := literal_iff.mp ok
  exact u.heap.node_allocate _

def input (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (i id : ObjectId) (extra : Option ObjectId) (exactSlots : Bool := false) : Plan S :=
  capture fun w _ =>
    after (seq (literal r ctx i id extra) (entries r i id extra exactSlots)) fun t _ =>
      t.heap.node i = some (table r id extra) ∧ Bag r ctx.params ctx.first id t ∧
      Stored r ctx.params t ctx.other extra ∧ w.extendsHeap t

theorem input_iff :
    Pass (input r ctx i id extra) w a t b ↔ Input r ctx w i id extra t ∧ b = a := by
  rw [input,capture_iff,after_iff,seq_iff]
  constructor
  · rintro ⟨⟨z,l,first,enum⟩,node,bag,stored,keep⟩
    obtain ⟨events,rfl⟩ := (entries_iff (table_node first)).mp enum
    obtain ⟨⟨v,u,left,right,idx,made⟩,rfl⟩ := literal_iff.mp first
    exact ⟨⟨⟨v,u,z,left,right,idx,made,events⟩,node,bag,stored,keep⟩,rfl⟩
  · rintro ⟨⟨⟨v,u,z,left,right,idx,made,events⟩,node,bag,stored,keep⟩,same⟩
    subst b
    have first := (literal_iff (a:=a) (ctx:=ctx)).mpr ⟨⟨v,u,left,right,idx,made⟩,rfl⟩
    exact ⟨⟨z,a,first,(entries_iff (table_node first)).mpr ⟨events,rfl⟩⟩,node,bag,stored,keep⟩

end JsProof.Test262.TemporalChainComposition
