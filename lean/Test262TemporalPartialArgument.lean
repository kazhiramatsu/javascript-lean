import Test262TemporalPartialSource

/-!
Argument evaluation, including fresh symbols and an empty array.
For an empty array the missing properties are proved through both
Array.prototype and Object.prototype. Evidence survives allocation
of the remaining rows before an array traversal begins.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

def arrayObject (r : Realm) := Arrays.build (some r.arrayProto) 0 []

def Blank (r : Realm) (w : World S) (i : ObjectId) :=
  w.heap.node i = some (arrayObject r) ∧ w.internal i = none

theorem arrayFields (h : Home r e f w) (a : Blank r w i) : Fields w i [] := by
  obtain ⟨base,node,parent,missing⟩ := h.arrays
  obtain ⟨o,last,root,rest⟩ := h.clean
  intro k
  have absent : (arrayObject r).own k.key = none := by cases k <;> rfl
  refine ⟨3,fun _ => ⟨_,Search.parent a.1 absent rfl
    (.parent node (missing k) parent (.missing last (rest k) root)),Objects.Read.absent⟩⟩

inductive Evidence (r : Realm) (f : Family) (w : World S) : V → Prop
  | basic (d : Values.Datum) : Evidence r f w (.primitive d)
  | symbol (s : SymbolId) : Evidence r f w (.symbol s)
  | branded {j : ObjectId} {g : Family} : Ready r w g j → excluded g = true →
      Evidence r f w (.object j)
  | plain {j : ObjectId} {xs : Bag} : TemporalTypes.Stored r xs j w → refuses f xs = true →
      Evidence r f w (.object j)
  | array {j : ObjectId} : Blank r w j → Evidence r f w (.object j)

theorem Evidence.more (ev : Evidence r f w x) (ext : w.extendsHeap t) : Evidence r f t x := by
  cases ev with
  | basic => exact .basic _
  | symbol => exact .symbol _
  | branded known no => exact .branded (known.preserved ext) no
  | plain known no => exact .plain (known.preserved ext) no
  | array a =>
    obtain ⟨node,slot⟩ := ext.2 _ _ a.1
    exact .array ⟨node,slot.trans a.2⟩

theorem Evidence.reject (ev : Evidence r f w x) (h : Home r e f w) : Rejected f w x := by
  cases ev with
  | basic d => exact .early fun get _ => Partial.primitive w d get
  | symbol s => exact .early fun get _ => Partial.symbol w s get
  | branded known no => exact TemporalPartial.branded known no
  | plain obj no => exact refused obj.2 (fields obj h.clean) no
  | array a => exact refused a.2 (arrayFields h a) (by cases f <;> rfl)

inductive Argument where
  | sample (v : Sample)
  | record (xs : Bag)
  | fresh (g : Family) (s : Source)
  | array
  | self
  deriving Lean.ToExpr

def Argument.bad (f : Family) : Argument → Bool
  | .record xs => refuses f xs
  | .fresh g s => usable g s
  | .self => excluded f
  | _ => true

inductive Evaluate (strict : Bool) (r : Realm) (i : ObjectId) (w : World S) :
    Argument → V → World S → Prop
  | scalar {v : Sample} {x : V} {t : World S} :
      TemporalTypes.Evaluate w [v] [x] t → Evaluate strict r i w (.sample v) x t
  | record {j : ObjectId} {xs : Bag} {t : World S} :
      TemporalTypes.Made r w xs j t → Evaluate strict r i w (.record xs) (.object j) t
  | array {j : ObjectId} {t : World S} :
      TemporalTypes.Literal r w [] j t → Evaluate strict r i w .array (.object j) t
  | fresh {g : Family} {s : Source} {j : ObjectId} {t : World S} :
      Constructed strict r w g s j t → Evaluate strict r i w (.fresh g s) (.object j) t
  | self : Evaluate strict r i w .self (.object i) w

theorem evaluate (strict : Bool) (live : Home r e f w) (obj : Ready r w f i)
    {a : Argument} (ok : a.bad f = true) :
    ∃ x t, Evaluate strict r i w a x t ∧ Evidence r f t x ∧ w.extendsHeap t := by
  cases a with
  | sample s =>
    cases s with
    | basic d => exact ⟨_,_,.scalar (.basic .nil),.basic d,World.unchanged _⟩
    | fresh => exact ⟨_,_,.scalar (.fresh .nil),.symbol _,World.unchanged _⟩
  | self => exact ⟨_,_,.self,.branded obj ok,World.unchanged _⟩
  | record xs =>
    obtain ⟨_,_,made,held,ext⟩ := TemporalTypes.made r w xs
    exact ⟨_,_,.record made,.plain held ok,ext⟩
  | array =>
    obtain ⟨_,node,slot,ext⟩ := World.push_state w (arrayObject r) none
    exact ⟨_,_,.array ⟨arrayObject r,rfl,rfl,rfl⟩,.array ⟨node,slot⟩,ext⟩
  | fresh g s =>
    obtain ⟨_,_,made,ext⟩ := construct strict live (g := g) (s := s) ok
    exact ⟨_,_,.fresh made,.branded made.ready made.permitted,ext⟩

end JsProof.Test262.TemporalPartial
