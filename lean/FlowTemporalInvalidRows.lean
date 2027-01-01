import FlowTemporalInvalidBinding

/-!
Evaluate nested row literals in source order, then allocate the dense
outer array. A size failure never creates the outer array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

variable {row : Row} {rows : List Row} {vs : Arrays.Slots}

def entry (r : TemporalInvalid.Realm) : Row → Code S V
  | .single x => .done (text x)
  | .pair x y => (allocate (pair r x y)).bind fun i => .done (.object i)
  | .triple x y z => (allocate (triple r x y z)).bind fun i => .done (.object i)

theorem entry_iff : Runs sys (entry r row) w v t ↔ Element r w row v t := by
  constructor
  · intro ran
    cases row with
    | single => cases ran; exact .plain
    | pair =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .tuple rfl
    | triple =>
      obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .three rfl
  · intro ok
    cases ok with
    | plain => exact .done
    | tuple | three => exact Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done

theorem entry_preserves (ok : Element r w row v t) : w.extendsHeap t := by
  cases ok with
  | plain => exact World.unchanged _
  | tuple | three => exact World.push_preserves _ _ _

def entries (r : TemporalInvalid.Realm) : List Row → Code S Arrays.Slots
  | [] => .done []
  | head :: rest => (entry r head).bind fun v =>
      (entries r rest).bind fun vs => .done (some v :: vs)

theorem entries_iff : Runs sys (entries r rows) w vs t ↔ Elements r w rows vs t := by
  induction rows generalizing w vs with
  | nil =>
    exact ⟨fun ran => by cases ran; exact .nil,fun ok => by cases ok; exact .done⟩
  | cons head rest ih =>
    rw [entries,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,one,tail⟩
      obtain ⟨_,_,many,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .cons (entry_iff.mp one) (ih.mp many)
    · intro ok
      cases ok with
      | cons one many => exact ⟨_,_,entry_iff.mpr one,Runs.bind (ih.mpr many) .done⟩

theorem entries_preserve (ok : Elements r w rows vs t) : w.extendsHeap t := by
  induction ok with
  | nil => exact World.unchanged _
  | cons one _ ih => exact World.append (entry_preserves one) ih

def outer (r : TemporalInvalid.Realm) (vs : Arrays.Slots) : Code S ObjectId :=
  match Arrays.literal (some r.arrayProto) vs with
  | none => .blocked "outer array literal too long"
  | some o => allocate o

theorem outer_iff : Runs sys (outer r vs) w a t ↔
    ∃ o, Arrays.literal (some r.arrayProto) vs = some o ∧
      a = w.heap.nodes.length ∧ t = w.push o none := by
  rw [outer]
  cases h : Arrays.literal (some r.arrayProto) vs with
  | none => exact ⟨(fun bad => by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some obj =>
    constructor
    · intro ran
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp ran
      exact ⟨_,rfl,rfl,rfl⟩
    · rintro ⟨_,eq,rfl,rfl⟩
      cases eq
      exact allocate_iff.mpr ⟨rfl,rfl⟩

def array (r : TemporalInvalid.Realm) (rows : List Row) : Code S ObjectId :=
  (entries r rows).bind (outer r)

theorem array_iff : Runs sys (array r rows) w a t ↔ Built r w rows a t := by
  rw [array,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,many,out⟩
    obtain ⟨_,hit,equal,final⟩ := outer_iff.mp out
    exact ⟨_,_,_,entries_iff.mp many,hit,equal,final⟩
  · rintro ⟨_,_,_,many,hit,equal,final⟩
    exact ⟨_,_,entries_iff.mpr many,outer_iff.mpr ⟨_,hit,equal,final⟩⟩

theorem array_preserves (ok : Built r w rows a t) : w.extendsHeap t := by
  obtain ⟨_,_,_,many,_,_,rfl⟩ := ok
  exact World.append (entries_preserve many) (World.push_preserves _ _ _)

end JsProof.Test262.TemporalInvalidComposition
