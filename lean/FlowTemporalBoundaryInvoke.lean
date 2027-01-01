import FlowTemporalBoundaryArgument

/-!
Receiver lookup uses the initial heap. The entry check observes the
post-argument heap. Only then may date arithmetic and result allocation
succeed. The stored result calendar is the source calendar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Invoke Step)

def arithmetic (p : Params) (sub : Bool) (v : DateValue) (d : Amount) (z : DateValue)
    (rest : Plan S) : Plan S :=
  before (fun _ _ => Shift.Valid p.system p.kind v) <|
  before (fun _ _ => d.allowed p.kind = true) <|
  before (fun _ _ => Shift.Outcome p.system p.kind v (d.orient sub) false (.normal z)) rest

theorem arithmetic_iff {rest : Plan S} :
    Pass (arithmetic p sub v d z rest) w a t b ↔ Step p sub v d z ∧ Pass rest w a t b := by
  rw [arithmetic,before_iff,before_iff,before_iff]
  exact ⟨fun ⟨good,valid,action,more⟩ => ⟨⟨good,valid,action⟩,more⟩,
    fun ⟨op,more⟩ => ⟨op.input,op.amount,op.result,more⟩⟩

def invoke (r : Host) (p : Params) (sub : Bool) (id : ObjectId) (v : DateValue)
    (src : Source) (j : ObjectId) (z : DateValue) : Plan S :=
  capture fun w a =>
    before (fun _ _ => At r.host p v w a id) <|
      probe id (key (TemporalBoundary.Parser.method sub)) (.object (r.op sub)) <|
        choose fun i =>
          seq (supply r i src) <|
            before (fun u _ => ∀ cont : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
              enter u.slots (.require p.kind.family) (.object id) [.object i] u.heap cont =
                cont id [.object i] u.heap) <|
              arithmetic p sub v src.amount z <|
                after (install r.prototype p z j) fun t b =>
                  id ≠ j ∧ At r.host p z t b j ∧ Extension w a t b

theorem invoke_iff : Pass (invoke r p sub id v src j z) w a t b ↔
    Invoke r p sub id v src w a j z t b := by
  rw [invoke,capture_iff,before_iff,probe_iff,choose_iff]
  constructor
  · rintro ⟨receiver,lookup,i,rest⟩
    obtain ⟨u,l,first,tail⟩ := seq_iff.mp rest
    obtain ⟨arg,rfl⟩ := supply_iff.mp first
    obtain ⟨gate,step⟩ := before_iff.mp tail
    obtain ⟨shift,last⟩ := arithmetic_iff.mp step
    obtain ⟨made,fresh,slot,keep⟩ := after_iff.mp last
    exact ⟨receiver,lookup,⟨i,u,arg,gate,install_iff.mp made⟩,shift,fresh,slot,keep⟩
  · rintro ⟨receiver,lookup,⟨i,u,arg,gate,made⟩,shift,fresh,slot,keep⟩
    exact ⟨receiver,lookup,i,seq_iff.mpr ⟨u,_,supply_iff.mpr ⟨arg,rfl⟩,before_iff.mpr
      ⟨gate,arithmetic_iff.mpr ⟨shift,after_iff.mpr ⟨install_iff.mpr made,fresh,slot,keep⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
