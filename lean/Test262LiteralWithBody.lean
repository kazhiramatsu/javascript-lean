import Test262LiteralMethod
import Test262ProxyWithResolution

/-!
Property shorthand performs GetValue before defining the data property. Object environment resolution happens in the lexical scope of with. A failed HasProperty trap aborts before the unscopables mask, and a throwing mask getter aborts before GetBindingValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralWith
open ProxyWith
open Objects (ObjectId)
open GeneratorMeta (V key unpack repack)
def append (i : ObjectId) (name : String) (v : V) : Eval Unit :=
  alter fun s => do
    let h ← LiteralMethod.data s.heap i (key name) v
    pure {s with heap := h}

def shorthand (i : ObjectId) (scope : Scope) (name : String) : Eval Unit :=
  readName scope false name >>= append i name

def literal (scope : Scope) (name : String) : Eval Unit :=
  action (fun s => some (s.fresh ProxyCall.dataObject)) >>= fun i => shorthand i scope name

theorem initialized {scope name s t v} (i : ObjectId)
    (done : (readName scope false name).run s = some (.normal v,t)) :
    (shorthand i scope name).run s = (append i name v).run t := chain_normal done

theorem wrote {scope name s t v u} (i : ObjectId)
    (done : (readName scope false name).run s = some (.normal v,t))
    (finish : (shorthand i scope name).run s = some (.normal (),u)) :
    LiteralMethod.Defined t.heap i (key name) (.full (.fresh v)) u.heap ∧
      u.events = t.events := by
  rw [initialized i done] at finish
  obtain ⟨w,ok,last⟩ := unpack finish
  obtain ⟨next,defined,ok⟩ := unpack ok
  cases ok
  cases last
  exact ⟨LiteralMethod.put_iff.mp defined,rfl⟩

theorem interrupted {scope name s t why}
    (err : (resolve name scope).run (s.fresh ProxyCall.dataObject).2 = some (.abrupt why,t)) :
    (literal scope name).run s = some (.abrupt why,t) :=
  chain_abrupt (f := readName scope false name) (g := append (s.fresh ProxyCall.dataObject).1 name)
    (chain_abrupt (f := resolve name scope) (g := RefRead false) err)

theorem trap_abort {s t i x why}
    (err : (probe .resolve i x).run (s.fresh ProxyCall.dataObject).2 = some (.abrupt why,t))
    (scope : Scope) : (literal (i::scope) x).run s = some (.abrupt why,t) :=
  interrupted (has_abrupt err)

theorem mask_abort {s t u i x why}
    (hit : (probe .resolve i x).run (s.fresh ProxyCall.dataObject).2 = some (.normal true,t))
    (err : (get i unscopables).run t = some (.abrupt why,u))
    (scope : Scope) : (literal (i::scope) x).run s = some (.abrupt why,u) := by
  apply interrupted
  rw [resolve]
  apply chain_abrupt
  apply selected_iff.mpr
  apply Selected.present hit
  rw [checkMask]
  exact chain_abrupt err

theorem missing_no_mask {s t i x}
    (miss : (probe .resolve i x).run (s.fresh ProxyCall.dataObject).2 = some (.normal false,t))
    (scope : Scope) :
    (literal (i::scope) x).run s =
      (shorthand (s.fresh ProxyCall.dataObject).1 scope x).run t := by
  change (shorthand (s.fresh ProxyCall.dataObject).1 (i::scope) x).run
    (s.fresh ProxyCall.dataObject).2 = _
  unfold shorthand readName
  generalize eq : (s.fresh ProxyCall.dataObject).1 = dst
  change ((Eval.chain (Eval.chain _ _) _).run _) = (Eval.chain (Eval.chain _ _) _).run _
  simp only [Eval.chain,no_unscopables (scope := scope) miss]

end JsProof.Test262.LiteralWith
