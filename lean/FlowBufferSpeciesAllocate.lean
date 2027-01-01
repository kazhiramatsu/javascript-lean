import FlowBufferSpeciesChoose

/-!
A custom species call allocates its this object before returning
the chosen value. A separate optional save records the destination's
identity. Validation occurs after these effects and distinguishes
aliases of a shared data block from aliases of an ordinary object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSpeciesComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSpecies
open DataViewFlow (Trace)
variable {p : BufferSpecies.Program} {h t u : Slice.Store} {k : Place} {v : Objects.Value}
  {s strict : Bool} {length : Nat} {w : Window} {body : Body} {result : Slice.Result}
  {xs ys : List Action} {log : List Slice.Result}


def provision (s : Bool) (n : Nat) (save : Bool) : Code Store Block :=
  .read fun h =>
    let (i,t) := h.allocate {prototype := some 2}
    let b : Block := ⟨i,i,some (fixed s n)⟩
    .write t <|
      if save then .write {t with extra := some i} (.done b) else .done b

theorem provision_eq (s : Bool) (n : Nat) (save : Bool) (h : Store) :
    effect (provision s n save) h = some (allocate h s n save) := by
  cases save <;> rfl

def custom (s : Bool) (length count : Nat) (body : Body) : Code Store Block :=
  .read fun h =>
    .write (h.allocate {}).2 <|
      match body with
      | .absent => .blocked "custom constructor body missing"
      | .source => .done (source s length)
      | .plain => .read fun t =>
        let (id,u) := t.allocate {}
        .write u (.done ⟨id,id,none⟩)
      | .buffer n save => provision s (n.getD count) save

def build (s : Bool) (length count : Nat) (body : Body) : ObjectId → Code Store Block
  | 1 => provision s count false
  | 4 => custom s length count body
  | _ => .blocked "unsupported species invocation"

theorem build_eq (s : Bool) (length count : Nat) (body : Body) (id : ObjectId) (h : Store) :
    effect (build s length count body id) h = construct s length count body h id := by
  match id with
  | 0 | 1 | 2 | 3 | _ + 5 => rfl
  | 4 =>
    cases body with
    | buffer n save => exact provision_eq s (n.getD count) save (h.allocate {}).2
    | _ => rfl

def extent (s : Bool) (w : Window) (src dst : Block) (b : Slots) : Code Store Decision :=
  if s && src.data == dst.data then .done (.refuse .sameData)
  else if !s && src.id == dst.id then .done (.refuse .sameObject)
  else if b.size < w.count then .done (.refuse .short)
  else if s then .done (.ready w.count)
  else match src.slots with
    | some (.array n _) => .done (.ready (min w.count (n-w.first)))
    | _ => .done (.refuse .detachedSource)

def validate (s : Bool) (w : Window) (src dst : Block) : Code Store Decision :=
  match dst.slots with
  | none => .done (.refuse .absent)
  | some b =>
    if b.isShared != s then .done (.refuse .wrongKind)
    else if !(active b) then .done (.refuse .detached)
    else extent s w src dst b

theorem validated (s : Bool) (w : Window) (src dst : Block) (h : Store) :
    effect (validate s w src dst) h = some (post s w src dst,h) := by
  rw [validate,post]
  cases dst.slots with
  | none => rfl
  | some b =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [extent]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · cases src.slots with
                | none => rfl
                | some b => cases b <;> rfl

end JsProof.Test262.BufferSpeciesComposition
