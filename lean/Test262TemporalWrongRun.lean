import Test262TemporalWrongCall

/-!
Each group builds a new dense outer array. An assertion can allocate
a caught error before the next callback, loop iteration or declaration.
Heap extension keeps every earlier operand and realm binding valid.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {ctor getter fn : ObjectId} {p : Program} {g : Group}
  {strict dynamic : Bool} {v x opt : V}

open TemporalInfinity (Along Sequence)

def Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (i fn : ObjectId) (dynamic : Bool) (g : Group) (x : V) (w z : World S) :=
  ∃ v label u, TemporalCalendar.Open w v (some label) x ∧
    Sequence (Call strict r e p i dynamic v) g.attempts w u ∧
    OptionalLoop strict r e p fn dynamic g.withOptions v u z

theorem body (strict : Bool) (live : Global r e p.site w) (ok : Checked p)
    (shared : Shared r w p.site p.binding i) (printer : Printable w r fn)
    (valid : Group.OK p.site p.binding p.path dynamic g) (pair : Pair p.path dynamic w x) :
    ∃ z, Body strict r e p i fn dynamic g x w z ∧ w.extendsHeap z := by
  obtain ⟨v,label,openRow,bad⟩ := pair
  obtain ⟨u,direct,wu⟩ := calls strict live ok shared valid bad
  obtain ⟨z,extra,uz⟩ := optionalLoop strict (live.preserved wu) ok (printer.later wu) valid (bad.later wu)
  exact ⟨z,⟨v,label,u,openRow,direct,extra⟩,World.append wu uz⟩

def Table (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (i fn : ObjectId) (dynamic : Bool) (g : Group) (w z : World S) :=
  ∃ xs u j y, Evaluate r w g.rows xs u ∧ TemporalTypes.Literal r u xs j y ∧
    TemporalTypes.Walk (Body strict r e p i fn dynamic g) j xs.length y 0 xs z

theorem table (strict : Bool) (live : Global r e p.site w) (ok : Checked p)
    (shared : Shared r w p.site p.binding i) (printer : Printable w r fn)
    (lib : Library w r p.path.target ctor getter) (valid : Group.OK p.site p.binding p.path dynamic g) :
    ∃ z, Table strict r e p i fn dynamic g w z ∧ w.extendsHeap z := by
  obtain ⟨xs,u,rows,size,wu,good⟩ := evaluate lib valid.ready
  have small : xs.length ≤ Arrays.maxLength := size.symm ▸ valid.small
  obtain ⟨j,y,arr,items,uy⟩ := TemporalTypes.literal r u small
  have many : Along (Body strict r e p i fn dynamic g) xs y := by
    intro x mem a ya
    have wa := World.append wu (World.append uy ya)
    exact body strict (live.preserved wa) ok (shared.preserved wa) (printer.later wa)
      valid (good x mem a (World.append uy ya))
  obtain ⟨z,steps,yz⟩ := walk many items
  exact ⟨z,⟨xs,u,j,y,rows,arr,steps⟩,World.append wu (World.append uy yz)⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (fn : ObjectId) (w z : World S) :=
  ∃ i a u y, TemporalInvalid.Setup r w p.binding i a ∧ Initial strict r e p a u ∧
    Table strict r e p i fn true p.first u y ∧ Table strict r e p i fn false p.second y z ∧
    w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S) (ctor getter fn : ObjectId),
    Global r e p.site w → Library w r p.path.target ctor getter → Printable w r fn →
      ∃ z, Executed strict r e p fn w z

theorem verified (h : check p = true) (strict : Bool) : Verified strict p := by
  have ok := checked h
  refine ⟨ok,?_⟩
  intro S r e w ctor getter fn live lib printer
  obtain ⟨i,a,setup,shared,wa⟩ := TemporalInvalid.setup r w (s := p.site) (b := p.binding) ok.setup
  obtain ⟨u,start,au⟩ := initial strict (live.preserved wa) ok
  have wu := World.append wa au
  obtain ⟨y,one,uy⟩ := table strict (live.preserved wu) ok (shared.preserved au)
    (printer.later wu) (lib.later wu) ok.first
  have wy := World.append wu uy
  obtain ⟨z,two,yz⟩ := table strict (live.preserved wy) ok (shared.preserved (World.append au uy))
    (printer.later wy) (lib.later wy) ok.second
  exact ⟨z,i,a,u,y,setup,start,one,two,World.append wy yz⟩

theorem realized (h : Verified strict p) :
    ∃ r e ctor getter fn, ∃ w z : World Unit, Global r e p.site w ∧
      Library w r p.path.target ctor getter ∧ Printable w r fn ∧ Executed strict r e p fn w z := by
  have live := Example.global p.site p.path.target
  have lib := Example.library p.site p.path.target
  have printer := Example.printable p.site p.path.target
  obtain ⟨_,run⟩ := h.2 Unit _ _ _ _ _ _ live lib printer
  exact ⟨_,_,_,_,_,_,_,live,lib,printer,run⟩

end JsProof.Test262.TemporalWrong
