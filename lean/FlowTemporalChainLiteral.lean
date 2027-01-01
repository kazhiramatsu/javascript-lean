import FlowTemporalChainInput

/-!
The pair and outer array identities are determined by the order
of evaluation. Construct a representative input from the initial
realm without a witness for unobserved metadata.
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

open TemporalChain (table Extra Stored)
open TemporalMerge (origin)
open TemporalWith (bagWorld)

def second (r : TemporalMerge.Realm) (p : Params)
    (other : Option Fields) (w : World S) : Option ObjectId × World S :=
  match other with
  | none => (none,w)
  | some x => (some w.heap.nodes.length,bagWorld r (origin p x) w)

def initTable (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (w : World S) : ObjectId × ObjectId × Option ObjectId × World S :=
  let id := w.heap.nodes.length
  let v := bagWorld r (origin ctx.params ctx.first) w
  let (extra,u) := second r ctx.params ctx.other v
  (u.heap.nodes.length,id,extra,u.push (table r id extra) none)

theorem second_image (ok : Extra r p w other extra t) :
    second r p other w = (extra,t) := by
  cases ok with
  | none => rfl
  | some made => rw [made.made.2.1,made.made.2.2];rfl

theorem literal_image (ok : Pass (literal r ctx i id extra) w a t b) :
    initTable r ctx w = (i,id,extra,t) := by
  obtain ⟨⟨v,u,bag,added,rfl,rfl⟩,_⟩ := literal_iff.mp ok
  obtain ⟨_,rfl,rfl⟩ := bag.made
  dsimp only [initTable,bagWorld]
  rw [second_image added]

def inputImage (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (w : World S) : ObjectId × ObjectId × Option ObjectId × World S :=
  let (i,id,extra,u) := initTable r ctx w
  (i,id,extra,output r id extra u)

theorem input_image (ok : Pass (input r ctx i id extra true) w a t b) :
    inputImage r ctx w = (i,id,extra,t) ∧ Pass (input r ctx i id extra) w a t b := by
  rw [input,capture_iff,after_iff,seq_iff] at ok ⊢
  obtain ⟨⟨u,l,made,steps⟩,retained⟩ := ok
  have eq := table_node made
  obtain ⟨out,same⟩ := (collected eq).mp steps
  rw [ite_eq_left rfl] at out
  rw [inputImage,literal_image made]
  subst t
  exact ⟨rfl,⟨u,l,made,(collected eq).mpr ⟨rfl,same⟩⟩,retained⟩

theorem input_exact (live : TemporalMerge.Live r ctx.params w) (a : Calendars) :
    ∃ i id extra t, inputImage r ctx w = (i,id,extra,t) ∧
      Pass (input r ctx i id extra true) w a t a ∧
      Pass (input r ctx i id extra) w a t a := by
  obtain ⟨id,v,prep⟩ := TemporalMerge.prepare live.clean (origin ctx.params ctx.first)
  obtain ⟨h,u,second,stored,vu⟩ := TemporalChain.extra (live.keep prep.kept) ctx.other
  obtain ⟨_,node,_,uz⟩ := World.push_state u (table r id h) none
  have zt := (enumeration node).2
  have ut := World.append uz zt
  have vt := World.append vu ut
  have run : Pass (input r ctx u.heap.nodes.length id h true) w a
      (output r id h (u.push (table r id h) none)) a :=
    capture_iff.mpr (after_iff.mpr ⟨seq_iff.mpr ⟨_,_,literal_iff.mpr ⟨⟨_,_,prep,second,rfl,rfl⟩,rfl⟩,
      canonical_entries node⟩,(zt.2 _ _ node).1,prep.stored.preserved vt,stored.keep ut,
      World.append prep.kept vt⟩)
  exact ⟨_,_,_,_,(input_image run).1,run,(input_image run).2⟩

end JsProof.Test262.TemporalChainComposition
