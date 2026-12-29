import ObjectTypedTransferClone

/-!
Connect a physical byte copy to the internal typed-array dispatch.
Only primitive offsets are admitted by this particular byte machine.
Numeric conversion callbacks can use the more general success lemma.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

open ArraySearch (truncate)
open DataViews (Bytes)

variable {S : Type} {ops : Ops S} {ctx : Context} {h t u : Heap S}
  {dst src i n m : Nat} {d : Number} {source target : Info}

theorem accepted_copy (fits : n+i ≤ target.length) (same : source.big = target.big)
    (written : ops.copy h dst i src n = some (.normal (),t)) :
    Runs ctx ops h (.range dst target (some i) (.typed src source.big) n)
      ⟨.result,.normal,t⟩ := by
  refine .next (q:=.copy dst i src n) ?_
    (.next (q:=.stop .result .normal) ⟨.normal (),written,rfl⟩ .stop)
  rw [Step,action,choose,ite_eq_right (Nat.not_lt_of_ge fits),ite_eq_left same]
  exact ⟨rfl,rfl⟩

theorem typed_success (brand : typed ops.has ctx.receiver = some dst)
    (cast : ops.toNumber h ctx.offset = some (.normal d,t)) (step : truncate d = .natural i)
    (live : ops.info t dst = some target) (slot : typed ops.has ctx.source = some src)
    (read : ops.info t src = some source) (fits : source.length+i ≤ target.length)
    (same : source.big = target.big)
    (written : ops.copy t dst i src source.length = some (.normal (),u)) :
    Runs ctx ops h .start ⟨.result,.normal,u⟩ := by
  refine offset_normal brand cast ?_
  rw [step]
  exact .next (target_live live) (.next (typed_source slot read)
    (accepted_copy fits same written))

variable {slots : Slots} {load : Observe} {a b : Witness} {bytes : Bytes} {offset : Value}

structure Present (slots : Slots) (load : Observe) (w : Witness) (n : Nat) : Prop where
  slot : slots w.id = some w.view
  current : load w.view.buffer = w.capacity
  size : w.length = some n

theorem Present.inspect (live : Present slots load a n) :
    Transfer.inspect slots load a.id = some ⟨n,Species.big a.view.element⟩ := by
  refine inspect_iff.mpr ⟨_,live.slot,?_,rfl⟩
  rw [witness,live.current]
  exact live.size

theorem Present.object (live : Present slots load a n) :
    typed (branded slots) (.object a.id) = some a.id := by
  rw [typed,branded,live.slot];rfl

def scalarOffset : Value → Option Number
  | .primitive .undef => some .nan
  | .primitive (.number x) => some x
  | _ => none

def rawOps (slots : Slots) (load : Observe) : Ops Bytes where
  has := branded slots
  info _ := inspect slots load
  calls _ _ _ h := (.typeError,h)
  toNumber h x := (scalarOffset x).map fun v => (.normal v,h)
  box _ _ := none
  put _ _ _ _ := none
  copy h dst i src n := do
    let s ← slots src
    let t ← slots dst
    let a := witness load src s
    let b := witness load dst t
    guard (s.element = t.element ∧ a.length = some n)
    return (.normal (),{h with extra:=rawCopy a b i h.extra})

def remote (a b : Witness) (x : Value) : Context :=
  ⟨.object b.id,.object a.id,x⟩

theorem raw_step (srcOK : Present slots load a n) (dstOK : Present slots load b m)
    (same : a.view.element = b.view.element) (h : Heap Bytes) :
    (rawOps slots load).copy h b.id i a.id n =
      some (.normal (),{h with extra:=rawCopy a b i h.extra}) := by
  rw [rawOps]
  dsimp only
  refine Assign.bind_some_iff.mpr ⟨_,srcOK.slot,Assign.bind_some_iff.mpr ⟨_,dstOK.slot,?_⟩⟩
  have s : witness load a.id a.view = a := by rw [witness,srcOK.current]
  have t : witness load b.id b.view = b := by rw [witness,dstOK.current]
  rw [s,t]
  have ok : a.view.element = b.view.element ∧ a.length = some n := ⟨same,srcOK.size⟩
  rw [guard,ite_eq_left ok];rfl

theorem raw_run (srcOK : Present slots load a n) (dstOK : Present slots load b m)
    (same : a.view.element = b.view.element) (fits : i+n ≤ m)
    (cast : scalarOffset offset = some d) (step : truncate d = .natural i)
    (h : Heap Bytes) :
    Runs (remote a b offset) (rawOps slots load) h .start
      ⟨.result,.normal,{h with extra:=rawCopy a b i h.extra}⟩ ∧
    Copied a b i n m h.extra (rawCopy a b i h.extra) := by
  refine ⟨?_,copied same srcOK.size dstOK.size fits h.extra⟩
  refine typed_success (ctx:=remote a b offset) (ops:=rawOps slots load) (t:=h)
    dstOK.object ?_ step dstOK.inspect srcOK.object srcOK.inspect ?_ ?_
    (raw_step srcOK dstOK same h)
  · change (scalarOffset offset).map _ = _
    rw [cast];rfl
  · exact (Nat.add_comm i n) ▸ fits
  · exact congrArg Species.big same

end JsProof.Objects.TypedArrays.Transfer
