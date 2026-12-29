import Test262DateNoSlotRealm
import ObjectDateISO

/-!
An early brand failure makes every continuation unreachable, including
argument conversions in setters. The ISO executable also returns its
typed missing-slot result. Exception objects remain in later heaps.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DateNoSlot
open Objects Objects.Dates
open GeneratorMeta (V)

structure Row where
  method : Method
  receiver : Option DateBrand.Receiver
  args : List V
  typeError : Bool
  deriving Lean.ToExpr

structure Program where
  saved : Option Values.Text
  rows : List Row
  deriving Lean.ToExpr

inductive Arguments (v : V) (w : W) : Option DateBrand.Receiver → V → W → Prop where
  | direct : Arguments v w none (.object 1) w
  | borrowed : DateBrand.Evaluated realm w v r self t → Arguments v w (some r) self t

theorem arguments {v w} (pre : Ready w) (bare : DateBrand.Bare w v)
    (r : Option DateBrand.Receiver) :
    ∃ self t, Arguments v w r self t ∧ w.extendsHeap t ∧ t.slot self = none := by
  cases r with
  | none => exact ⟨_,_,.direct,w.refl,(DateBrand.Bare.plain pre.protoNode pre.live.bare).empty⟩
  | some input =>
    obtain ⟨_,_,ran,ext,missing⟩ := DateBrand.evaluated realm input bare
    exact ⟨_,_,.borrowed ran,ext,missing⟩

inductive History (saved : V) : W → List Row → W → Prop where
  | nil : History saved w [] w
  | more : Resolved w m → Arguments saved w input self t →
      DateBrand.Rejected t self args →
      (m = .iso → ISO.run t self = some .typeError) →
      DateRealm.Caught realm t u → History saved u rows last →
      History saved w (⟨m,input,args,true⟩::rows) last

theorem history {v w rows} (pre : Ready w) (bare : DateBrand.Bare w v)
    (ok : List.all rows Row.typeError = true) :
    ∃ t, History v w rows t ∧ w.extendsHeap t := by
  induction rows generalizing w with
  | nil => exact ⟨_,.nil,w.refl⟩
  | cons r rs ih =>
    obtain ⟨m,input,args,kind⟩ := r
    rw [List.all_cons,Bool.and_eq_true] at ok
    have correct : kind = true := ok.1
    cases correct
    obtain ⟨_,_,supplied,step,empty⟩ := arguments pre bare input
    obtain ⟨_,caught,next⟩ := DateRealm.caught (pre.keep step).live
    have after := World.append step next
    obtain ⟨_,later,last⟩ := ih (pre.keep after) (bare.keep after) ok.2
    exact ⟨_,.more (pre.resolves m) supplied (fun _ => (rejected_iff args).mpr empty)
      (fun _ => ISO.type_iff.mpr empty) caught later,World.append after last⟩

def check (p : Program) := supported p.saved && p.rows.all Row.typeError

def Verified (p : Program) :=
  ∃ v w t, Prepared p.saved v w ∧ History v w p.rows t ∧
    initial.extendsHeap t ∧ t.heap.extra = 0

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨yes,all⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨_,_,saved,live,bare,ext⟩ := prepared yes
  obtain ⟨_,ran,post⟩ := history live bare all
  have total := World.append ext post
  exact ⟨_,_,_,saved,ran,total,total.1⟩

end JsProof.Test262.DateNoSlot
