import Test262AnnexGlobalPrepare

/-!
Execution uses the common declaration copier and ordinary [[Set]] on the projected global with that same receiver. The nodes, global object and side effects must agree. Existing enumerable and configurable attributes survive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

def store (b : Block) (u : State) : Option State := do
  let v ← AnnexEval.executeBlock .global b u
  let x := enter u b.result
  let h := view x.state
  let (.normal true,t) ← Objects.set DescriptorScripts.invoke h globalId (key "f")
    x.localF self h.nodes.length | none
  guard (t.nodes = (view v).nodes)
  guard (t.node globalId = some v.globals)
  guard (t.extra.invalid = false)
  pure v

structure Published (b : Block) (u v : State) : Prop where
  selected : b.form.selected = some .f
  copied : AnnexEval.Installed .global b.result u v
  set : ∃ t, Objects.Set DescriptorScripts.invoke (view (enter u b.result).state)
    globalId (key "f") (enter u b.result).localF self (view (enter u b.result).state).nodes.length
    (.normal true,t) ∧ t.nodes = (view v).nodes ∧ t.node globalId = some v.globals ∧
    t.extra.invalid = false

theorem store_iff : store b u = some v ↔ Published b u v := by
  constructor
  · intro ok
    obtain ⟨_,executed,ok⟩ := unpack ok
    obtain ⟨⟨c,_⟩,assignment,ok⟩ := unpack ok
    cases c with
    | normal flag =>
      cases flag with
      | false => cases ok
      | true =>
        obtain ⟨_,nodes,ok⟩ := unpack ok
        obtain ⟨_,g,ok⟩ := unpack ok
        obtain ⟨_,valid,eq⟩ := unpack ok
        cases eq
        obtain ⟨hit,installed⟩ := AnnexEval.executeBlock_iff.mp executed
        exact ⟨hit,installed,_,Objects.set_iff.mpr assignment,allowed nodes,allowed g,allowed valid⟩
    | _ => cases ok
  · rintro ⟨selected,copied,_,op,nodes,here,valid⟩
    exact repack (AnnexEval.executeBlock_iff.mpr ⟨selected,copied⟩)
      (repack (Objects.set_iff.mp op) (repack (permit nodes) (repack (permit here)
        (repack (permit valid) rfl))))

theorem Published.attributes (op : Published b u v) (ready : Prepared k b.form s u) :
    clean v ∧ v.globals.own (key "_f") = alternate b.form ∧
    v.globals.own (key "f") = some ((flags k).data (enter u b.result).localF) := by
  obtain ⟨_,write,eq⟩ := unpack op.copied.frame
  obtain ⟨_,_,_,old,rfl⟩ := AnnexEval.overwrite_iff.mp write
  change u.globals.own (key "f") = _ at old
  cases ready.retained.symm.trans old
  cases eq
  exact ⟨(Objects.Object.own_put_other _ (by decide : key "global" ≠ key "f") _).trans
    ready.aliasKept,(Objects.Object.own_put_other _ (by decide : key "_f" ≠ key "f") _).trans
    ready.after,Objects.Object.own_put ..⟩

def fn := AnnexProperty.fn

theorem Published.callable (op : Published b u v) (ready : Prepared k b.form s u) :
    (enter u b.result).localF = fn ∧ get v .global .f = some fn ∧
    invoke v fn = some b.result.value := by
  have identity : (enter u b.result).localF = fn := by
    rw [enter,AnnexEval.allocate,ready.fresh];rfl
  rw [← identity]
  exact ⟨rfl,op.copied.target,op.copied.call⟩

end JsProof.Test262.AnnexGlobal
