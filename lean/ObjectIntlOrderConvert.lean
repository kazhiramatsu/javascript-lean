import ObjectIntlOrderTrap

/-!
The observer's primitive is captured by an accessor returning a
method. ToString and ToNumber require different hints. Reading an object
for a boolean option performs neither method call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Observer
open Values (Text)

def converter : Conversion.Operations State where
  get h i key := get getter h i key (.object i) 1
  callable _ value :=
    match value with
    | .object 7 | .object 8 => true
    | _ => false
  call h fn self args :=
    match fn,self,args with
    | .object 7,.object 4,[] => some (.normal h.extra.captured,push h (.called h.extra.current .number))
    | .object 8,.object 4,[] =>
      match h.extra.captured with
      | .primitive (.text text) =>
        some (.normal (.primitive (.text text)),push h (.called h.extra.current .string))
      | _ => none
    | _,_,_ => none

def ops (symbol : SymbolId) : Order.Hooks State where
  read h k := Proxies.get hooks getter h 1 (field k) (.object 1)
  ops := ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,converter,symbol,fun _ _ => none⟩

def converted (s : State) (hint : Conversion.Hint) :=
  add (add s (.getter s.current hint)) (.called s.current hint)

def after (st : State) (k : String) (entry : Entry) :=
  let got := afterGet st k entry
  match entry with
  | .text _ => converted got .string
  | .three => converted got .number
  | .yes | .absent => got

def textual (s : Intl.Service) (k : String) :=
  match Order.how s k (.object 4) with
  | .text => true
  | _ => false

theorem asText {s k} (h : textual s k = true) : Order.how s k (.object 4) = .text := by
  unfold textual at h
  split at h <;> first | assumption | cases h

def valid (s : Intl.Service) (k : String) : Entry → Bool
  | .absent => true
  | .yes => decide (s = .dateTime ∧ k = "hour12")
  | .three => decide (s = .dateTime ∧ k = "fractionalSecondDigits")
  | .text t => textual s k &&
      Strings.allowed t && Order.accepts s k t

theorem text (b : Bag) (st : State) (k : String) (x : Text) (id : SymbolId)
    (ok : Strings.allowed x = true) :
    Strings.Coerced (ops id).ops (realm b (afterGet st k (.text x))) (.object 4)
      .string (ops id).ops.codec.asText (.normal x,realm b (after st k (.text x))) := by
  refine .value (x:=.primitive (.text x)) (Conversion.Exotic.run_iff.mp rfl) ?_
  change (do let t ← some x; if Strings.allowed t then some (Completion.normal t) else none) = _
  dsimp only [Bind.bind,Option.bind]
  rw [ok]
  rfl

theorem number (b : Bag) (st : State) (k : String) (id : SymbolId) :
    Strings.Coerced (ops id).ops (realm b (afterGet st k .three)) (.object 4)
      .number (ops id).ops.codec.asNumber (.normal (.ofNat 3),realm b (after st k .three)) :=
  .value (x:=.primitive (.number (.ofNat 3))) (Conversion.Exotic.run_iff.mp rfl) rfl

theorem accepted {s k v} (b : Bag) (st : State) (id : SymbolId) (ok : valid s k v = true) :
    Order.Converted s (ops id).ops (realm b (afterGet st k v)) k v.proxy (realm b (after st k v)) := by
  cases v with
  | absent => exact .defaults rfl
  | yes =>
    rw [valid,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .truthy rfl rfl
  | three =>
    rw [valid,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .numeric rfl (number b st _ id)
  | text x =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact .text (asText ok.1.1) (text b st k x id ok.1.2) ok.2

end JsProof.Objects.Intl.Options.Observer
