import ObjectIntlFormatWorld

/-!
A cached bound format function retains its instance, its format
settings and its identity through every subsequent construction.
This handles repeated reads interleaved with BigInt.toLocaleString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
structure Cached (d : Data) (r : Request) (i f : Nat) (w : World) : Prop where
  ready : Frame r w.heap
  node : w.heap.node i = some {prototype:=some 3}
  old : i < indexed w
  cached : w.heap.extra.instances i = some ⟨.number,some f⟩
  capture : w.heap.extra.captures f = some (.number,i)
  settings : w.settings i = some (slots d r)

variable {d : Data} {r : Request} {w : World} {i f : Nat}

theorem Cached.access (c : Cached d r i f w) : Access i f w w :=
  accessor c.ready c.node (fun _ _ => Bound.reused c.cached ..)

def bound (d : Data) (r : Request) (w : World) := remember (indexed w) (build d r w)
def idOf (d : Data) (r : Request) (w : World) := indexed (build d r w)

structure Opened (d : Data) (r : Request) (w : World) : Prop where
  run : Built d r w
  first : Access (indexed w) (idOf d r w) (build d r w) (bound d r w)
  fresh : (build d r w).heap.node (idOf d r w) = none
  active : Cached d r (indexed w) (idOf d r w) (bound d r w)

theorem opened (d : Data) (a : Frame r w.heap) : Opened d r w := by
  have b := built d a
  obtain ⟨fresh,_,cache,cap,_⟩ := Bound.remembered .number 4 (indexed w) (build d r w).heap
  have first : Access (indexed w) (idOf d r w) (build d r w) (bound d r w) :=
    accessor b.ready b.node (fun _ _ => Bound.first b.init ..)
  exact ⟨b,first,fresh,b.ready.bound _,Heap.allocate_preserves b.node {prototype:=some 4},
    Nat.lt_trans (build_growth d r w) (remember_growth (indexed w) (build d r w)),
    cache,cap,b.slotsRead⟩

theorem Cached.later (c : Cached d r i f w) : Cached d r i f (build d r w) := by
  have ne := Nat.ne_of_lt c.old
  have next := built d c.ready
  refine ⟨next.ready,staged_node ?_ _,Nat.lt_trans c.old (build_growth _ _ _),?_,?_,?_⟩
  · exact Heap.allocate_preserves c.node {prototype:=some 3}
  · change (stage r (created w)).extra.instances i = _
    rw [staged_data]
    exact (Bound.other ne _ _).trans c.cached
  · change (stage r (created w)).extra.captures f = _
    rw [staged_data];exact c.capture
  · exact (Bound.other ne _ _).trans c.settings

def callback (d : Data) (w : World) (f : Nat) (_receiver : Value) (args : List Value) :
    Option Values.Text := do
  let some (.number,owner) := w.heap.extra.captures f | none
  let some ⟨.number,_⟩ := w.heap.extra.instances owner | none
  let config ← w.settings owner
  let x ← convert d (← args.head?)
  return d.format config x

theorem Cached.call (c : Cached d r i f w) (self : Value) (x : Input) (rest : List Value) :
    callback d w f self (x.value :: rest) = some (answer d r x) := by
  unfold callback
  rw [c.capture]
  dsimp only
  rw [c.cached]
  dsimp only
  rw [c.settings]
  change ((convert d x.value).bind fun a => some (d.format (slots d r) a)) = _
  rw [prepared];rfl

end JsProof.Objects.Intl.Format
