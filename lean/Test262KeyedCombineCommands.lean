import Test262KeyedCombineObserve

/-!
Join evaluation, lexical bindings, explicit writes and every harness
observation in order. Fresh declarations cannot shadow a binding in
the same block. Closing a block only clears lexical data.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

def writable (s : State) (b : Binding) (x : String) :=
  match b with
  | .update => KeyedTable.writable s b x
  | _ => (ObjectBox.lookup s.heap x).isNone

def leave (s : State) : State :=
  {s with heap := {s.heap with extra := {s.heap.extra with locals := []}},consts := []}

def run (s : State) : Cmd → Option State
  | .bind b x e => do
    guard (writable s b x)
    let (v,t) ← eval s e
    return KeyedTable.assign t b x v
  | .same a expected => do
    let (v,t) ← eval s a
    guard (decide (v = .primitive expected))
    return t
  | .identity x y expected => do
    let same ← identical s x y
    guard (decide (same = expected))
    return s
  | .belongs x derived expected => do
    let yes ← membership s x derived
    guard (decide (yes = expected))
    return s
  | .compare a expected => compare s a expected
  | .cls which => derive s which
  | .patch => patched s
  | .restore => restore s
  | .leave => some (leave s)

def Step (s z : State) : Cmd → Prop
  | .bind b x e => writable s b x = true ∧
      ∃ v t, Evaluated s v t e ∧ z = KeyedTable.assign t b x v
  | .same a expected => Evaluated s (.primitive expected) z a
  | .identity x y expected => Identical s x y expected ∧ z = s
  | .belongs x derived expected => Member s x derived expected ∧ z = s
  | .compare a expected => Compared s a expected z
  | .cls which => Derived s which z
  | .patch => Patched s z
  | .restore => ObjectBox.lookup s.heap "originalAdd" = some original ∧ Changed s original z
  | .leave => z = leave s

theorem step_sound {s z : State} {cmd : Cmd} (ok : run s cmd = some z) : Step s z cmd := by
  cases cmd with
  | bind =>
    obtain ⟨_,free,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,read,done⟩ := unpack ok
    cases done
    exact ⟨guarded free,_,_,eval_sound read,rfl⟩
  | same =>
    obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    cases of_decide_eq_true (guarded eq)
    exact eval_sound read
  | identity =>
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    cases of_decide_eq_true (guarded eq)
    exact ⟨identical_iff.mp read,rfl⟩
  | belongs =>
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    cases of_decide_eq_true (guarded eq)
    exact ⟨membership_iff.mp read,rfl⟩
  | compare => exact compare_sound ok
  | cls _ => exact derived_iff.mp ok
  | patch => exact patch_iff.mp ok
  | restore => exact restore_iff.mp ok
  | leave => exact (Option.some.inj ok).symm
end JsProof.Test262.KeyedCombine
