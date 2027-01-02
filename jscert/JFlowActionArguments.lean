import JFlowActionChoice

/-!
Each argument reads the bindings updated by earlier arguments.
A successful list has one result per argument, including extra ones.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

open CallArguments
variable {es : List Flow.Expr} {name : String} {i : Nat} {fn : Flow.Decl}

abbrev argv (xs : List Int) := xs.map big

structure Arguments (m : Module) (keys : List String) (rights : Rights)
    (es : List Flow.Expr) where
  code : Checked m keys rights argv (arguments m es)
  size : ∀ f xs, (code.compute f).result = .ok xs → xs.length = es.length

def Arguments.nil : Arguments m keys rights [] where
  code := simple _ (.ok []) (by intro s sys; rw [arguments]; exact .done)
  size := by intro f xs eq; cases eq; rfl

def Arguments.step (first : Numeric m keys rights e) (rest : Arguments m keys rights es) :
    Checked m keys rights argv (arguments m (e :: es)) := by
  let k := fun v => Act.bind (arguments m es) fun vs => Act.pure (v :: vs)
  let build := fun x => rest.code.thenValue (send:=argv)
    (fun vs => Act.pure (big x :: vs)) (fun xs => .ok (x :: xs)) (fun _ _ _ => .done)
  apply (first.bind k build).change
  intro cs s f out t scope
  rw [arguments]
  rfl

def Arguments.cons (first : Numeric m keys rights e) (rest : Arguments m keys rights es) :
    Arguments m keys rights (e::es) where
  code := Arguments.step first rest
  size := by
    intro f xs hit
    let old := first.compute f
    let next := Journal.applyTo f old.log
    change (old.next (fun x => (rest.code.compute next).thenValue
      (fun ys => .ok (x :: ys)))).result = .ok xs at hit
    rw [Record.next] at hit
    cases h : old.result with
    | error => rw [h] at hit; cases hit
    | ok x =>
      rw [h] at hit
      change ((rest.code.compute next).thenValue (fun ys => .ok (x :: ys))).result = .ok xs at hit
      rw [Record.thenValue] at hit
      cases g : (rest.code.compute next).result with
      | error => rw [g] at hit; cases hit
      | ok ys =>
        rw [g] at hit
        cases hit
        exact congrArg Nat.succ (rest.size next _ g)

def collect (read : (e : Flow.Expr) → Option (Numeric m keys rights e)) :
    (es : List Flow.Expr) → Option (Arguments m keys rights es)
  | [] => some Arguments.nil
  | e::es => do return Arguments.cons (← read e) (← collect read es)

theorem Arguments.length (args : Arguments m keys rights es)
    (scope : Scope m s keys f rights) {vs : List Val}
    (ran : Runs (guarded m cs) (arguments m es) s (.ok vs) t) :
    vs.length = es.length ∧ t = Journal.run s (args.code.compute f).log := by
  obtain ⟨_,value,state⟩ := (args.code.iff scope).mp ran
  refine ⟨?_,state⟩
  rw [Record.exit] at value
  cases h : (args.code.compute f).result with
  | error => rw [h] at value; cases value
  | ok xs =>
    rw [h] at value
    cases value
    rw [argv,List.length_map]
    exact args.size f xs h

end JsProof.JSCert.FlowBridge.Effects
