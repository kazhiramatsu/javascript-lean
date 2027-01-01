import FlowTemporalInfinitySpread

/-!
Capture the fresh address of the argument after spread checks, then
allocate an overflow record only when supplied. The second allocation
cannot change the captured record or its internal slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalWorld (allocate allocate_iff)

def supply (r : TemporalInvalid.Realm) : Option Text → Code S (List V)
  | none => .done []
  | some x => (allocate (overflow r x)).bind fun i => .done [.object i]

theorem supply_iff : Runs sys (supply r opt) w more t ↔ Supply r w opt more t := by
  constructor
  · intro ran
    cases opt with
    | none => cases ran; exact .absent
    | some x =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done; exact .present x
  · intro h
    cases h with
    | absent => exact .done
    | present => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done

theorem supply_state (ok : Supply r w opt more t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases ok with
  | absent => exact ⟨World.unchanged _,rfl⟩
  | present => exact ⟨World.push_preserves _ _ _,rfl⟩

def makeArgument (r : TemporalInvalid.Realm) (p : TemporalInfinity.Program)
    (j : ObjectId) (k : Part) (v : V) (opt : Option Text) : Code S (ObjectId × List V) :=
  seq (spread p j) <|
    (allocate (entry r p.values k v)).bind fun b =>
    (supply r opt).bind fun more => .done (b,more)

theorem argument_iff : Runs sys (makeArgument r p j k v opt) w (b,more) t ↔
    Argument r p j k v w opt b more t := by
  rw [makeArgument,seq_iff]
  constructor
  · rintro ⟨_,checked,later⟩
    obtain ⟨copied,rfl⟩ := spread_iff.mp checked
    obtain ⟨_,_,alloc,rest⟩ := Runs.bind_iff.mp later
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp alloc
    obtain ⟨_,_,stored,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨fresh,node,blank,_⟩ := World.push_state w (entry r p.values k v) none
    have held : Holds r _ _ p.values k v := ⟨node,blank⟩
    have next := supply_iff.mp stored
    exact ⟨copied,fresh,rfl,next,held.preserved (supply_state next).1⟩
  · intro ok
    rw [ok.next]
    exact ⟨_,spread_iff.mpr ⟨ok.spread,rfl⟩,Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩)
      (Runs.bind (supply_iff.mpr ok.supply) .done)⟩

theorem argument_state (ok : Argument r p j k v w opt b more t) :
    w.extendsHeap t ∧ t.symbol = w.symbol :=
  ⟨World.append (World.push_preserves _ _ _) (supply_state ok.supply).1,(supply_state ok.supply).2⟩

end JsProof.Test262.TemporalInfinityComposition
