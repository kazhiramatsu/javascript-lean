import ObjectIntlFormatCapture
import ObjectInvoke

/-!
The primitive GetV path boxes its base and calls the toLocaleString
method with the original primitive. Each method creates its own
NumberFormat, reads the fresh settings and formats its argument.
The reference bound function remains usable in the resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Locales (text)

def Input.proto : Input → Nat
  | .number _ => 1
  | .big _ => 2

def Input.fn : Input → Nat
  | .number _ => 7
  | .big _ => 8

def unpack : Value → Option Input
  | .primitive (.big z) => some (.big z)
  | .primitive (.number n) => some (.number n)
  | _ => none

theorem unpacked (x : Input) : unpack x.value = some x := by cases x <;> rfl

def params (r : Request) : List Value :=
  [if r.locales = .ambient then .undef else .object 5,
   if r.options = .omitted then .undef else .object 6]

def boxed (w : World) (x : Input) : World :=
  ⟨(w.heap.allocate {prototype:=some x.proto}).2,w.settings⟩

def after (d : Data) (r : Request) (w : World) (x : Input) :=
  build d r (boxed w x)

def ops (d : Data) (r : Request) (w : World) : Invocation.Operations Bound.Data where
  realm := ⟨0,fun v => (unpack v).map Input.proto,fun s _ _ => s⟩
  get h i k v := Objects.get (fun _ _ _ t => (.typeError,t)) h i k v 2
  callable _ j := decide (j = 7 ∨ j = 8)
  call h j self args := do
    let x ← unpack self
    guard (j = x.fn ∧ args = params r)
    let start : World := ⟨h,w.settings⟩
    let t := build d r start
    let config ← t.settings (indexed start)
    return (.normal (text (d.format config (direct d x))),t.heap)

variable {d : Data} {r : Request} {w : World} {i f : Nat}

theorem Frame.method (a : Frame r w.heap) (x : Input) :
    w.heap.node x.proto = some (prototype x.fn) := by
  cases x with
  | number => exact a.number
  | big => exact a.big

theorem boxed_growth (w : World) (x : Input) : indexed w < indexed (boxed w x) := by
  change w.heap.nodes.length < (w.heap.nodes ++ [({prototype:=some x.proto} : Object)]).length
  rw [List.length_append];exact Nat.lt_succ_self _

theorem Cached.box (c : Cached d r i f w) (x : Input) : Cached d r i f (boxed w x) :=
  ⟨c.ready.allocated _,Heap.allocate_preserves c.node _,
   Nat.lt_trans c.old (boxed_growth w x),c.cached,c.capture,c.settings⟩

def Invoked (d : Data) (r : Request) (w : World) (x : Input) :=
  Invocation.Invoked (ops d r w) w.heap x.value key (params r)
    (.normal (text (answer d r x)),(after d r w x).heap)

theorem invoke (d : Data) (a : Frame r w.heap) (x : Input) : Invoked d r w x := by
  have prepared : Built d r (boxed w x) := built _ (a.allocated _)
  refine Invocation.Invoked.method (t:=(boxed w x).heap) (fn:=.object x.fn)
    (.property (t:=(boxed w x).heap) (i:=indexed w) ?_ ?_) (.called ?_ ?_)
  · cases x <;> rfl
  · have node : (boxed w x).heap.node x.proto = some (prototype x.fn) :=
      Heap.allocate_preserves (a.method x) _
    exact get_iff.mp ⟨some ⟨x.proto,.data (.object x.fn) true false true⟩,
      .parent (o:={prototype:=some x.proto}) (Heap.node_allocate _ _) rfl rfl
        (.own node (Object.own_put _ _ _)),.data⟩
  · cases x <;> rfl
  · dsimp only [ops]
    rw [unpacked]
    change (guard (x.fn = x.fn ∧ params r = params r) >>= fun _ =>
      ((after d r w x).settings (indexed (boxed w x))).bind fun config =>
        some (Completion.normal (text (d.format config (direct d x))),(after d r w x).heap)) = _
    rw [guard,ite_eq_left (And.intro rfl rfl)]
    unfold after
    rw [prepared.slotsRead];rfl

structure Both (d : Data) (r : Request) (w : World) (i f : Nat) (x : Input) : Prop where
  brand : x.branded
  get : Access i f w w
  format : ∀ self tail, callback d w f self (x.value::tail) = some (answer d r x)
  construct : Built d r (boxed w x)
  locale : Invoked d r w x
  valid : Values.Text.Representable (answer d r x)
  keep : Cached d r i f (after d r w x)

theorem Cached.both (c : Cached d r i f w) (x : Input) : Both d r w i f x :=
  ⟨x.checked,c.access,fun self => c.call self x,built d (c.box x).ready,
    invoke d c.ready x,d.safe _ _,(c.box x).later⟩

end JsProof.Objects.Intl.Format
