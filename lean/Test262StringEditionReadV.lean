import Test262StringEditionRealm

/-! ECMA-262 (2025) §§7.1.18, 7.3.3, 10.1.8 and 10.4.3.
ToObject materializes each primitive wrapper. The original primitive
is still the receiver of [[Get]]. Even an indexed String wrapper has
no own symbol key to hide this particular inherited accessor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
open Objects
open Values (Datum Text)
open StringScripts (State World wrapperPrototype)

def remember (s : State) (i : ObjectId) (v : Objects.Value) :=
  {s with wrappers := (i,v) :: s.wrappers}

def boxing : Boxing.Realm State := ⟨0,wrapperPrototype,remember⟩

def supported : Datum → Bool
  | .null | .undef => false
  | .text units => decide (units.length ≤ 4294967295) && units.all (fun u => u < 65536)
  | _ => true

theorem boxable (ok : supported d = true) : Boxing.Boxable (.primitive d) := by
  cases d with
  | null | undef => cases ok
  | text units =>
    obtain ⟨bound,valid⟩ := (Bool.and_eq_true ..).mp ok
    exact ⟨of_decide_eq_true bound,valid⟩
  | _ => trivial

def read (p : Setup) (h : World) (v : Objects.Value) (k : Key) : Option (Outcome State Objects.Value) := do
  let box ← Boxing.run boxing h .valueOf v
  match box.result with
  | .typeError => return (.typeError,box.heap)
  | .throwValue e => return (.throwValue e,box.heap)
  | .normal i => Objects.get (getter p.message) box.heap i k v 3

def ops (p : Setup) : Strings.Protocol.Ops State :=
  ⟨StringScripts.operations,symbol,read p⟩

theorem no_symbol (k : SymbolId) (n : Nat) (s : Text) (d : Descriptor) :
    ({properties := Assign.stringEntries n s ++ [(Assign.lengthKey,d)]} : Object).own
      (.symbol k) = none := by
  induction s generalizing n with
  | nil => rfl
  | cons _ _ ih => exact ih (n+1)

theorem wrapper_symbol {d : Datum}
    (ok : Assign.wrapper wrapperPrototype (.primitive d) = some o) (k : SymbolId) :
    o.prototype = wrapperPrototype (.primitive d) ∧ o.own (.symbol k) = none := by
  cases d with
  | null | undef => cases ok
  | text s =>
    rw [Assign.wrapper] at ok
    split at ok
    next =>
      cases ok
      exact ⟨rfl,no_symbol k 0 s (.data (.primitive (.number (.ofNat s.length))) false false false)⟩
    next => cases ok
  | _ => cases ok;exact ⟨rfl,rfl⟩

def Inherited (p : Setup) (h : World) (d : Datum) (i : ObjectId) (t : World) : Prop :=
  ∃ o, Assign.wrapper wrapperPrototype (.primitive d) = some o ∧
    Boxing.New h o i t ∧ Boxing.Executes boxing h .valueOf (.primitive d)
      ⟨.normal i,t,[.box (.primitive d) (.normal i)]⟩ ∧
    t.extra = remember h.extra i (.primitive d) ∧
    Search t i p.property 3 (some ⟨p.target.proto,accessor⟩) ∧
    Get (getter p.message) t i p.property (.primitive d) 3 (raise p.message t)

theorem inherited (own : Own p h) (kind : p.target.accepts d = true)
    (ok : supported d = true) :
    ∃ i t, Inherited p h d i t ∧ read p h (.primitive d) p.property = some (raise p.message t) := by
  obtain ⟨base,found,descriptor⟩ := own
  obtain ⟨o,i,t,built,ran,fresh,data⟩ :=
    Boxing.wrapped boxing h (boxable ok) (mode:=.valueOf) (by trivial)
  obtain ⟨proto,absent⟩ := wrapper_symbol built p.selector.id
  have chain : Search t i p.property 3 (some ⟨p.target.proto,accessor⟩) :=
    .parent fresh.shape absent (proto.trans (family kind).1) (.own (fresh.kept _ _ found) descriptor)
  have got : Get (getter p.message) t i p.property (.primitive d) 3 (raise p.message t) := by
    refine ⟨_,chain,?_⟩
    exact Read.getter (g:=getterId) (s:=none) (e:=false) (c:=false)
  refine ⟨i,t,⟨o,built,fresh,Boxing.run_iff.mp ran,data,chain,got⟩,?_⟩
  rw [read,ran]
  exact get_iff.mp got

end JsProof.Test262.StringEdition
