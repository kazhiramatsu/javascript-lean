import Test262RegExpRecompileInvoke

/-! A normal assignment uses the original receiver. The descriptor
form creates an ordinary object and changes the value and writability
in a single call of Object.defineProperty. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open RegExpExec (lastKey)
open PrimitiveHome (key)
open StringScripts (getter)

def number (n : Nat) := Values.Datum.number (.ofNat n)

def position (m : Machine) (i : ObjectId) (n : Nat) : Option Machine := do
  let h ← RegExpMatchReject.put m.heap i lastKey (.primitive (number n))
  return {m with heap := h}

def Positioned (m : Machine) (i : ObjectId) (n : Nat) (t : Machine) :=
  Set getter m.heap i lastKey (.primitive (number n)) (.object i) 3 (.normal true,t.heap) ∧
    t.slots = m.slots

theorem positioned (ok : position m i n = some t) : Positioned m i n t := by
  obtain ⟨h,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨RegExpMatchReject.written hit,rfl⟩

def fields (n : Nat) : RegExpMatch.Fields :=
  [(key "value",.datum (number n)),(key "writable",.datum (.flag false))]

def lockWith (m : Machine) (i : ObjectId) (xs : RegExpMatch.Fields) : Option Machine := do
  let (d,h) ← RegExpMatch.fields m.heap xs
  let (c,t) ← Objects.Properties.defineProperty .object (StringFlags.hooks {}) h 3
    (.object i) lastKey (.object d)
  if c = .normal (.object i) then some {m with heap := t} else none

def LockedWith (m : Machine) (i : ObjectId) (xs : RegExpMatch.Fields) (t : Machine) :=
  ∃ d h, RegExpMatch.fields m.heap xs = some (d,h) ∧ m.heap.node d = none ∧
    Objects.Properties.defineProperty .object (StringFlags.hooks {}) h 3 (.object i)
      lastKey (.object d) = some (.normal (.object i),t.heap) ∧ t.slots = m.slots

theorem lockedWith (ok : lockWith m i xs = some t) : LockedWith m i xs t := by
  obtain ⟨⟨d,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,run,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    obtain ⟨_,_,_,_,fresh,_⟩ := RegExpMatch.object_created made
    cases done
    rw [yes] at run
    exact ⟨d,h,made,fresh,run,rfl⟩
  next => cases done

def lock (m : Machine) (i n : Nat) := lockWith m i (fields n)
def Locked (m : Machine) (i n : Nat) := LockedWith m i (fields n)
theorem locked (ok : lock m i n = some t) : Locked m i n t := lockedWith ok

end JsProof.Test262.RegExpRecompile
