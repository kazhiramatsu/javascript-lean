import Test262AsyncYieldStarObtain

/-!
Client assertions only read own immutable snapshots, dense arrays, and data-property names of receivers created by Setup.heap. The only possible function arguments in these snapshots are the paired resolving functions. Missing event slots and invalid chains fail closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def element {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => element xs n

def typeOf : Val → Val
  | .object i => textValue (ascii (if 30 ≤ i && i ≤ 33 then "function" else "object"))
  | .symbol _ => textValue (ascii "symbol")
  | .primitive .null => textValue (ascii "object")
  | .primitive .undef => textValue (ascii "undefined")
  | .primitive (.text _) => textValue (ascii "string")
  | .primitive (.flag _) => textValue (ascii "boolean")
  | .primitive (.big _) => textValue (ascii "bigint")
  | .primitive (.number _) => textValue (ascii "number")

def sizeValue (length : Nat) : Val := .primitive (.number (.ofNat length))

def memberAt (s : Setup) (h : Heap) (e : Event) : Member → Option Val
  | .name => some (textValue e.name)
  | .value => some ((e.value.map textValue).getD .undef)
  | .receiver => some ((e.receiver.map Objects.Value.object).getD .undef)
  | .receiverName => do
    let (v,_) ← read s h (← e.receiver) (key "name")
    return v
  | .length => do return sizeValue (← e.arguments).length
  | .argument i kind => do
    let x := (element (← e.arguments) i).getD .undef
    return if kind then typeOf x else x

def query (s : Setup) (h : Heap) (reply : Reply) : Query → Option Val
  | .value => some (textValue reply.value)
  | .done => some (.primitive (.flag reply.done))
  | .length => some (sizeValue h.extra.events.length)
  | .observed i k => do memberAt s h (← element h.extra.events i) k

def same : Val → Val → Bool
  | .primitive x,.primitive y => Harness.same x y
  | x,y => decide (x = y)

theorem same_iff (x y : Val) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,Harness.same_iff,decide_eq_true_eq,Objects.Value.primitive.injEq]

def checkClaims (s : Setup) (h : Heap) (reply : Reply) : List Claim → Option Bool
  | [] => some true
  | c :: rest => do
    let actual ← query s h reply c.query
    if same actual c.expected then checkClaims s h reply rest else return false

theorem claims_correct (s : Setup) (h : Heap) (reply : Reply) (cs : List Claim)
    (pass : checkClaims s h reply cs = some true) :
    ∀ c ∈ cs, query s h reply c.query = some c.expected := by
  induction cs with
  | nil => intro _ m; cases m
  | cons a rest ih =>
    rw [checkClaims] at pass
    cases readout : query s h reply a.query with
    | none => rw [readout] at pass; cases pass
    | some b =>
      rw [readout] at pass
      change (if same b a.expected then checkClaims s h reply rest else some false) = _ at pass
      cases matchValue : same b a.expected with
      | false => rw [matchValue] at pass; cases pass
      | true =>
        rw [matchValue] at pass
        intro c m
        cases m with
        | head => exact readout.trans (congrArg some ((same_iff _ _).mp matchValue))
        | tail _ m' => exact ih pass c m'

end JsProof.Test262.AsyncYieldStar
