import FlowTemporalStringOptionEntry

/-!
The visible fields and the stored value at the target are consequences
of allocation and heap extension. This removes the need to assume the
postconditions when the next plan checks actual reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

theorem exposed (clean : Clear r w) (ok : Opened strict r p a arg i args s w j x z) :
    w.extendsHeap z ∧ z.symbol = (if s = .symbol then w.symbol+1 else w.symbol) ∧
    Visible z j p.bag x ∧ Entry strict r p a arg i args s w z := by
  obtain ⟨t,actual,y,v,init,before,get,callable,read,sent,rfl,rfl,ent,slot,copy⟩ := ok
  obtain ⟨wt,symbol⟩ := sample_frame init
  obtain ⟨ty,unchanged⟩ := provided_frame sent
  obtain ⟨fresh,node,missing,yv⟩ := World.push_state y (config r p.bag x) none
  obtain ⟨vz,same⟩ := operand_frame copy
  have wz := World.append wt (World.append ty (World.append yv vz))
  have reads := visible (clean.options.preserved wz) (vz.2 _ _ node).1
  exact ⟨wz,same.trans (unchanged.trans symbol),reads,
    ⟨x,t,actual,y,_,_,init,before,get,callable,read,sent,rfl,fresh,rfl,missing,ent,slot,copy,
      reads,suppliedValue reads⟩⟩

theorem opened (h : Entry strict r p a arg i args s w z) :
    ∃ j x, Opened strict r p a arg i args s w j x z := by
  obtain ⟨x,t,actual,y,j,v,init,before,get,callable,read,sent,pos,_,push,_,ent,slot,copy,_⟩ :=
    h.callback
  exact ⟨j,x,t,actual,y,v,init,before,get,callable,read,sent,pos,push,ent,slot,copy⟩

theorem entry_frame (clean : Clear r w) (h : Entry strict r p a arg i args s w z) :
    w.extendsHeap z ∧ z.symbol = (if s = .symbol then w.symbol+1 else w.symbol) := by
  obtain ⟨_,_,init⟩ := opened h
  obtain ⟨ext,sym,_⟩ := exposed clean init
  exact ⟨ext,sym⟩

theorem continue_iff {next : ObjectId → V → Code S Unit}
    {R : World S → World S → Prop} (clean : Clear r w) (ctx : Bound r w p a arg i args)
    (link : ∀ {v : World S} {j x}, Opened strict r p a arg i args s w j x v → Visible v j p.bag x →
      (Flow.Runs sys (next j x) v () z ↔ R v z)) :
    Flow.Runs sys ((entry strict r p a arg i args s).bind fun (j,x) => next j x) w () z ↔
      ∃ v, Entry strict r p a arg i args s w v ∧ R v z := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,start,tail⟩
    have got := (entry_iff clean ctx).mp start
    obtain ⟨_,_,reads,h⟩ := exposed clean got
    exact ⟨_,h,(link got reads).mp tail⟩
  · rintro ⟨_,h,tail⟩
    obtain ⟨_,_,start⟩ := opened h
    obtain ⟨_,_,reads,_⟩ := exposed clean start
    exact ⟨(_,_),_,(entry_iff clean ctx).mpr start,(link start reads).mpr tail⟩

end JsProof.Test262.TemporalStringOptionComposition
