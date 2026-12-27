import Test262PromiseLiftDispatch

/-!
Restoring a configurable intrinsic changes only the chosen property. The empty-handler proxy preserves the proxy receiver for lookup and the overridden then call, without forwarding the native Promise brand. A primitive catch receiver is also preserved at the call boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId Object Key Descriptor)
open Async (bind_some)

theorem restored {h t : Heap} {id : ObjectId} {k : Key} {d : Descriptor}
    (ok : restore h id k d = some t) :
    t.extra.ledger = h.extra.ledger ∧ t.extra.captures = h.extra.captures ∧
    t.extra.trace = h.extra.trace ++ [.restore id k] ∧
    (∃ a old b, h.node id = some a ∧ a.own k = some old ∧ old.configurable = true ∧
        t.node id = some b ∧ b.own k = some d ∧
        ∀ other, other ≠ k → b.own other = a.own other) ∧
    (∀ j, j ≠ id → t.node j = h.node j) := by
  unfold restore at ok
  obtain ⟨a,node,ok⟩ := bind_some ok
  obtain ⟨old,own,ok⟩ := bind_some ok
  obtain ⟨config,ok⟩ := AsyncPromiseIter.guardSome ok
  cases ok
  exact ⟨rfl,rfl,rfl,⟨a,old,a.put k d,node,own,config,Objects.Heap.node_setNode node _,
    Object.own_put ..,fun _ ne => Object.own_put_other a ne d⟩,
    fun _ ne => Objects.Heap.node_setNode_other h ne _⟩

theorem Trial.preserve {p : Trial} {h k : Heap} (ok : p.finish h = some k) :
    k.extra.ledger = h.extra.ledger ∧ k.extra.captures = h.extra.captures ∧
    ∃ tail, k.extra.trace = h.extra.trace ++ tail := by
  unfold finish at ok
  cases a : p.ctor == .replace <;> rw [a] at ok
  · cases b : p.base == .proxy <;> rw [b] at ok
    · cases ok
      exact ⟨rfl,rfl,[],(List.append_nil _).symm⟩
    · have yes := restored (h := h) (id := proto) (k := thenKey) (d := methodDesc builtin) ok
      exact ⟨yes.1,yes.2.1,_,yes.2.2.1⟩
  · have yes := restored (h := h) (id := native) (k := speciesKey) (d := speciesDesc) ok
    exact ⟨yes.1,yes.2.1,_,yes.2.2.1⟩

theorem native_this (v : Val) (p : Trial) (plain : p.ctor ≠ .replace) :
    callGetter p.initial v = some (.normal v,log p.initial (.access getter v)) := by
  cases p with
  | mk method base ctor member args tests =>
    cases ctor <;> first | rfl | exact (plain rfl).elim

def proxyTrial : Trial := {method := .cleanup,base := .proxy,member := .counter}

def proxyLog : List Event := [.read ctorKey (.object target),.read speciesKey (.object native),
  .access getter (.object native),.read thenKey (.object target),.invoke voidHook (.object target)
  [undef,undef],.restore proto thenKey]

theorem proxy_forwarded :
    ∃ h, proxyTrial.run = some (.normal undef,h) ∧ h.extra.trace = proxyLog ∧
      h.extra.ledger = proxyTrial.initial.extra.ledger ∧ h.extra.captures = none ∧
      (h.node proto).bind (fun obj => obj.own thenKey) = some (methodDesc builtin) := by
  let t := log (log (log (log (log proxyTrial.initial (.read ctorKey (.object target)))
    (.read speciesKey (.object native))) (.access getter (.object native))) (.read thenKey (.object target)))
    (.invoke voidHook (.object target) [undef,undef])
  let out := log (t.setNode proto (proxyTrial.prototypeNode.put thenKey (methodDesc builtin))) (.restore proto thenKey)
  exact ⟨out,rfl,rfl,rfl,rfl,rfl⟩

theorem proxy_no_state (a b : Val) (h : Heap) :
    perform .proxy a b h = some (.typeError,h) ∧
    perform .prototype a b h = some (.typeError,h) := ⟨rfl,rfl⟩

theorem catch_primitive (v : Val) (ok : v ≠ undef) (defined : v ≠ .primitive .null)
    (args : List Val) :
    let p : Trial := {method := .recover,base := .primitive v,member := .counter,args := args}
    p.run = some (.normal undef,
      log (log p.initial (.read thenKey v)) (.invoke voidHook v [undef,first args])) := by
  cases v with
  | primitive d =>
    cases d <;> first | rfl | exact (ok rfl).elim | exact (defined rfl).elim
  | _ => rfl

theorem poison_skipped (args : List Val) :
    let p : Trial := {method := .chain,base := .plain,ctor := .accessor,args := args}
    p.run = some (.typeError,p.initial) := rfl

end JsProof.Test262.PromiseLift
