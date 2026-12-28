import Test262VariableGlobalStore
import Test262ForInGuardCount

/-!
The loop must both enumerate the projected declarations and update the global marker. A marker once set survives every later key. Additional ambient properties do not hide the fresh own declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open Objects
open Values (Text)
open Objects.ForIn (start Walk still)
open GeneratorMeta (key ascii flag unpack repack Store)
open VariableHoist (allocate)

def marker := key "enumed"
def cursor := key "__prop"
def attributes (v : Objects.Value) := Descriptor.data v true true false

def declared (x : String) := allocate false [marker,cursor,key x]

def changed (target k : Text) (g : Object) : Object :=
  let t := g.put cursor (attributes (.primitive (.text k)))
  if k = target then t.put marker (attributes (flag true)) else t

def writable (g : Object) (k : Key) : Bool :=
  match g.own k with
  | some (.data _ true true false) => true
  | _ => false

def visit (target k : Text) (h : Store) : Option Store := do
  let g ← h.node 0
  guard (writable g cursor && writable g marker)
  pure (h.setNode 0 (changed target k g))

def Marked (h : Store) :=
  ∃ g, h.node 0 = some g ∧ g.own marker = some (attributes (flag true))

theorem mark {target k h t} (ran : visit target k h = some t)
    (hit : k = target ∨ Marked h) : Marked t := by
  obtain ⟨g,node,ran⟩ := unpack ran
  obtain ⟨_,_,ran⟩ := unpack ran
  cases ran
  refine ⟨_,Heap.node_setNode node _,?_⟩
  rw [changed]
  dsimp only
  by_cases eq : k = target
  · rw [ite_eq_left eq]
    exact Object.own_put ..
  · rw [ite_eq_right eq,Object.own_put_other _ (show marker ≠ cursor from by decide)]
    obtain ⟨u,matchNode,marked⟩ := hit.resolve_left eq
    cases Option.some.inj (node.symm.trans matchNode)
    exact marked

theorem preserved {target h c ks t} (walk : Walk (visit target) h c ks t)
    (hit : target ∈ ks ∨ Marked h) : Marked t := by
  induction walk with
  | done => exact hit.resolve_left (by intro bad; cases bad)
  | skip _ _ ih => exact ih hit
  | emit _ update _ ih =>
    rcases hit with first|was
    · cases first with
      | head => exact ih (.inr (mark update (.inl rfl)))
      | tail _ later => exact ih (.inl later)
    · exact ih (.inr (mark update (.inr was)))

theorem visible {h : Store} {c keys t x}
    (walk : Walk (visit x) h c keys t) (hit : x ∈ keys) :
    keys.Nodup ∧ Marked t :=
  ⟨walk.once,preserved walk (.inl hit)⟩

theorem ambient_once {h t : Store} {id g keys }
    (node : h.node id = some g) (walk : Walk still h (start id) keys t)
    {x : Text} {v} (own : g.own (.string x) = some (attributes v)) :
    ForInGuard.count g x keys = 1 :=
  (ForInGuard.recorded node walk x).2.mpr ⟨_,own,rfl⟩

def keys (x : String) := [ascii "enumed",ascii "__prop",ascii x]

def iterate (x : String) :=
  Objects.ForIn.run (visit (ascii x)) 12 (world (declared x)) (start 0)

def enumerated (x : String) : Bool :=
  match iterate x with
  | none => false
  | some (order,_) => decide (order = keys x)

theorem enumeration {x} (ok : enumerated x = true) :
    ∃ t, Walk (visit (ascii x)) (world (declared x)) (start 0) (keys x) t ∧
      (keys x).Nodup ∧ Marked t := by
  rw [enumerated] at ok
  cases hit : iterate x with
  | none => rw [hit] at ok; cases ok
  | some pair =>
    obtain ⟨order,t⟩ := pair
    rw [hit] at ok
    have eq : order = keys x := of_decide_eq_true ok
    subst order
    have w := Objects.ForIn.sound hit
    exact ⟨t,w,visible w (.tail _ (.tail _ (.head _)))⟩

end JsProof.Test262.VariableGlobal
