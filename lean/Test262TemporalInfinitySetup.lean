import Test262TemporalInfinityProgram

/-!
The receiver and the spread source, where present, are initialized
once, before the array iterations. The remaining allocations cannot
replace an earlier binding or change the inherited accessors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}
  {p : Program} {j : ObjectId} {sym : SymbolId} {u : World S} {sign : Sign}
  {a : Trial} {opt : Option Text} {strict : Bool}

structure Initial (r : Realm) (sym : SymbolId) (p : Program) (w : World S) : Prop where
  live : Live r p.site w
  clean : Clean r w
  base : NumberHook.Base w r.objectProto sym

theorem Initial.preserved (h : Initial r sym p w) (e : w.extendsHeap t) :
    Initial r sym p t :=
  ⟨h.live.preserved e,h.clean.preserved e,h.base.preserved e⟩

structure Context (r : Realm) (sym : SymbolId) (p : Program) (i j : ObjectId) (w : World S)
    : Prop extends Initial r sym p w where
  shared : TemporalInvalid.Shared r w p.site p.binding i
  stored : p.spread = true → TemporalTypes.Stored r p.values j w

theorem Context.preserved (h : Context r sym p i j w) (e : w.extendsHeap t) :
    Context r sym p i j t :=
  ⟨h.toInitial.preserved e,h.shared.preserved e,fun yes => (h.stored yes).preserved e⟩

theorem Context.member (h : Context r sym p i j w) (ok : Checked p)
    (m : p.site.op.proto = true) : Ready r w p.site.family i := by
  apply h.shared
  apply ok.init
  intro eq
  rw [eq] at m
  cases m

theorem Context.read (h : Context r sym p i j w) (yes : p.spread = true) (key : Part) :
    TemporalTypes.Seen w j key (TemporalTypes.lookup key p.values) :=
  (h.stored yes).read h.clean key

inductive Binding (r : Realm) (p : Program) (w : World S) : ObjectId → World S → Prop where
  | skip : p.base = none → Binding r p w 0 w
  | create {j : ObjectId} {u : World S} : p.base = some p.values → TemporalTypes.Made r w p.values j u → Binding r p w j u

def Setup (r : Realm) (p : Program) (w : World S) (i j : ObjectId) (t : World S) :=
  ∃ u, TemporalInvalid.Setup r w p.binding i u ∧ Binding r p u j t

theorem setup (h : Initial r sym p w) (ok : Checked p) :
    ∃ i j t, Setup r p w i j t ∧ Context r sym p i j t ∧ w.extendsHeap t := by
  obtain ⟨i,u,start,shared,wu⟩ := TemporalInvalid.setup r w (s := p.site) (b := p.binding) ok.initial
  cases b : p.base with
  | none =>
    have no : p.spread = false := by
      have prop := ok.fits
      simp only [Program.fits,Bool.and_eq_true,decide_eq_true_eq] at prop
      rw [prop.1.1,b]; rfl
    exact ⟨_,_,_,⟨_,start,.skip b⟩,⟨h.preserved wu,shared,fun yes => by rw [no] at yes; cases yes⟩,wu⟩
  | some fields =>
    have eq : p.base = some p.values := by rw [Program.values,b]; rfl
    obtain ⟨j,t,made,stored,ut⟩ := TemporalTypes.made r u p.values
    have wt := World.append wu ut
    exact ⟨_,_,_,⟨_,start,.create eq made⟩,⟨h.preserved wt,shared.preserved ut,fun _ => stored⟩,wt⟩

end JsProof.Test262.TemporalInfinity
