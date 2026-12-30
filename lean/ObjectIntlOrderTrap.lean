import ObjectIntlOrderObserver

/-!
Forward the original receiver and check the target in the post-trap heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Observer
theorem forward (b : Bag) (st : State) (k : String) (receiver : Value) :
    Get getter (realm b st) 0 (field k) receiver 1
      (.normal (lookupAt b k).value,realm b st) := by
  have node : (realm b st).node 0 = some (table b) := rfl
  have slot := own b (field k)
  unfold lookupAt
  cases found : lookup (field k) b with
  | none =>
    rw [found] at slot
    exact ⟨none,.missing node slot (no_parent _),.absent⟩
  | some v =>
    rw [found] at slot
    exact ⟨some ⟨0,.fresh v.value⟩,.own node slot,.data⟩

theorem invoked (b : Bag) (st : State) (k : String) :
    trap (realm b st) (field k) (.object 1) =
      (.normal (lookupAt b k).proxy,realm b (afterGet st k (lookupAt b k))) := by
  have forwarded := get_iff.mp (forward b (add st (.read (ascii k))) k (.object 1))
  rw [show field k = .string (ascii k) from rfl,trap]
  dsimp only
  rw [show get getter (push (realm b st) (.read (ascii k))) 0 (.string (ascii k)) (.object 1) 1 =
    some (.normal (lookupAt b k).value,realm b (add st (.read (ascii k)))) from forwarded]
  cases lookupAt b k <;> rfl

theorem observed (b : Bag) (st : State) (k : String) :
    Proxies.get hooks getter (realm b st) 1 (field k) (.object 1) =
      some (.normal (lookupAt b k).proxy,realm b (afterGet st k (lookupAt b k))) := by
  have body : hooks.read (realm b st) 3 2 0 (field k) (.object 1) =
      (.normal (lookupAt b k).proxy,realm b (afterGet st k (lookupAt b k))) := invoked b st k
  rw [Proxies.read_normal (f:=3) (handler:=2) (t:=0) (o:=table b)
    rfl rfl rfl body rfl,own]
  cases lookup (field k) b <;> rfl

end JsProof.Objects.Intl.Options.Observer
