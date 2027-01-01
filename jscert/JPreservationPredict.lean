import JPreservationAction

/-!
An input-indexed specification of a fragment of the reduction relation.
The postconditions are functions of the input registers. Predictions
never require a pre-existing judgment or its result.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

inductive Key where
  | exprThis
  | literal
  | debuggerStmt
  | stop
  | skip
  | returned
  | returnedValue
  | raised
  | raisedValue
  | eval
  | evalValue
  | get
  | read
  | readResult
  | program
  | resume
  | cleanup

def Key.spelling : Key → String
  | .exprThis => "expr_this"
  | .literal => "expr_literal"
  | .debuggerStmt => "stat_debugger"
  | .stop => "stat_break"
  | .skip => "stat_continue"
  | .returned => "stat_return"
  | .returnedValue => "stat_return_1"
  | .raised => "stat_throw"
  | .raisedValue => "stat_throw_1"
  | .eval => "stat_expr"
  | .evalValue => "stat_expr_1"
  | .get => "spec_get_value"
  | .read => "spec_expr_get_value"
  | .readResult => "spec_expr_get_value_1"
  | .program => "prog_intro"
  | .resume => "spec_returns"
  | .cleanup => "stat_try_5"

private def decode : String → Option Key
  | "expr_this" => some .exprThis
  | "expr_literal" => some .literal
  | "stat_debugger" => some .debuggerStmt
  | "stat_break" => some .stop
  | "stat_continue" => some .skip
  | "stat_return" => some .returned
  | "stat_return_1" => some .returnedValue
  | "stat_throw" => some .raised
  | "stat_throw_1" => some .raisedValue
  | "stat_expr" => some .eval
  | "stat_expr_1" => some .evalValue
  | "spec_get_value" => some .get
  | "spec_expr_get_value" => some .read
  | "spec_expr_get_value_1" => some .readResult
  | "prog_intro" => some .program
  | "spec_returns" => some .resume
  | "stat_try_5" => some .cleanup
  | _ => none

theorem Key.tracked (k : Key) : watch k.spelling = true := by cases k <;> rfl

private theorem decoded (k : Key) : decode k.spelling = some k := by cases k <;> rfl

theorem Key.inj {k j : Key} (e : k.spelling = j.spelling) : k = j := by
  have same := congrArg decode e
  rw [decoded,decoded] at same
  exact Option.some.inj same

inductive Literal : T → T → Prop where
  | boolean (b : Bool) : Literal (.node "literal_bool" [flag b]) (flag b)
  | null : Literal (atom "literal_null") nullV
  | number (n : Values.Number) : Literal (.node "literal_number" [num n]) (num n)
  | text (u : Values.Text) : Values.Text.Representable u →
      Literal (.node "literal_string" [units u]) (units u)

inductive Atom (c : T) : T → T → Prop where
  | literal {l v} : Literal l v → Atom c (.node "expr_literal" [l]) v
  | receiver : Atom c (atom "expr_this") (c.atN 2)

def done (s r : T) := T.node "out_ter" [s,r]
def normalOut (s v : T) := done s (result "normal" v)
def answer (s v : T) := T.node "specret_val" [s,v]
def Exact (x : T) : T → Prop := fun o => o = x

/-- The coercion from resvalue to a numeric JavaScript value can turn
    an internal integer into a Number. Record this conversion explicitly
    when inverting the non-injective raw res_normal constructor. -/
def Gives (s v o : T) := ∃ raw, o = answer s raw ∧ asVal raw = v

inductive Predict (s c : T) : Key → List T → (T → Prop) → Prop where
  | receiver : Predict s c .exprThis [] (Exact (normalOut s (c.atN 2)))
  | literal {l v} : Literal l v → Predict s c .literal [l] (Exact (normalOut s v))
  | debuggerStmt : Predict s c .debuggerStmt [] (Exact (normalOut s emptyRV))
  | stopped {l} : Label l → Predict s c .stop [l] (Exact (done s (result "break" emptyRV l)))
  | continued {l} : Label l → Predict s c .skip [l] (Exact (done s (result "continue" emptyRV l)))
  | returned : Predict s c .returned [absent] (Exact (done s (result "return" undef)))
  | returnExpr {e v} : Atom c e v →
      Predict s c .returned [present e] (Exact (done s (result "return" v)))
  | returnValue {x} : Value s (asVal x) →
      Predict s c .returnedValue [answer s x] (Exact (done s (result "return" (asVal x))))
  | throwExpr {e v} : Atom c e v → Predict s c .raised [e] (Exact (done s (result "throw" v)))
  | throwValue {x} : Value s (asVal x) →
      Predict s c .raisedValue [answer s x] (Exact (done s (result "throw" (asVal x))))
  | eval {e v} : Atom c e v → Predict s c .eval [e] (Exact (normalOut s v))
  | evaluated {x} : Value s (asVal x) →
      Predict s c .evalValue [answer s x] (Exact (normalOut s (asVal x)))
  | get {x} : Value s (asVal x) → Predict s c .get [x] (Gives s (asVal x))
  | read {e v} : Atom c e v → Predict s c .read [e] (Gives s v)
  | readResult {v} : Value s v → Predict s c .readResult [normalOut s v] (Gives s v)
  | program (b : Bool) : Predict s c .program [flag b,nilV] (Exact (normalOut s emptyRV))
  | resume {t v} : StateOK t → Normal t v →
      Predict s c .resume [normalOut t v] (Exact (normalOut t v))
  | cleanup {t r v} : Result s r → StateOK t → Later s t → Normal t v →
      Predict s c .cleanup [r,normalOut t v] (Exact (done t r))

def Agrees (s c e o : T) :=
  ∀ {k xs post}, StateOK s → Context s c → Predict s c k xs post →
    e = .node k.spelling xs → post o

def Claim : Judgment → Prop
  | .javascript _ _ => watch "javascript" ≠ true
  | .prog s c e o => Agrees s.val c.val e.val o.val
  | .stat s c e o => Agrees s.val c.val e.val o.val
  | .expr s c e o => Agrees s.val c.val e.val o.val
  | .spec s c e o => Agrees s.val c.val e.val o.val

variable {s c e o v l : T}

theorem Literal.value (h : Literal l v) : Primitive v := by
  cases h with
  | boolean b => exact .boolean b
  | null => exact .null
  | number n => exact .number n
  | text u hu => exact .string u hu

theorem Literal.source (h : Literal l v) : Source .t_literal l := by
  cases h with
  | boolean b => exact .boolLiteral b
  | null => exact .null
  | number n => exact .numberLiteral n
  | text u hu =>
    exact .node rfl (.group13 .literal_string_1) r308 (.args (.text ⟨u,rfl,hu⟩) .noArgs)

theorem Atom.value (h : Atom c e v) (hc : Context s c) : Value s v := by
  cases h with
  | receiver => exact hc.receiver
  | literal l => exact .primitive l.value

theorem Atom.source (h : Atom c e v) : Source .t_expr e := by
  cases h with
  | receiver => exact .node rfl (.group12 .expr_this_0) r277 .noArgs
  | literal l => exact .node rfl (.group12 .expr_literal_1) r256 (.args l.source .noArgs)

theorem Atom.predict (h : Atom c e v) (hs : StateOK s) (hc : Context s c)
    (a : Agrees s c e o) : o = normalOut s v := by
  cases h with
  | receiver => exact a hs hc .receiver rfl
  | literal l => exact a hs hc (.literal l) rfl

theorem not_watched (h : watch e.tag = false) : Agrees s c e o := by
  intro k xs post _ _ _ eq
  rw [eq] at h
  exact False.elim (Bool.noConfusion (h.symm.trans k.tracked))

theorem other {g} (h : watch (head g) = false) : Claim g := by
  cases g with
  | javascript => exact Bool.noConfusion ∘ (fun (h : false = true) => h)
  | _ => exact not_watched h

theorem inputs {k xs} (h : (op {} k xs).ok = true) : xs.all T.ok = true := by
  cases e : xs.all T.ok with
  | true => rfl
  | false => simp [op,e,T.ok] at h

theorem unwrap {k xs} {tag : String} {ys}
    (route : Total.route k xs.length = some (k,xs.length,"node"))
    (e : op {} k xs = .node tag ys) : k = tag ∧ xs = ys := by
  cases ok : xs.all T.ok with
  | true => rw [node_eq route ok] at e; exact T.node.inj e
  | false =>
    have bad : op {} k xs = .fault k := by simp [op,ok]
    rw [bad] at e
    cases e

theorem onNode (k : Key) (xs : List T)
    (r : route k.spelling xs.length = some (k.spelling,xs.length,"node"))
    (body : ∀ {ys post}, StateOK s → Context s c → Predict s c k ys post → xs = ys → post o) :
    Agrees s c (op {} k.spelling xs) o := by
  intro j ys post hs hc pred eq
  obtain ⟨spell,args⟩ := unwrap r eq
  cases Key.inj spell
  exact body hs hc pred args

theorem idempotent (v : T) : asVal (asVal v) = asVal v := by cases v <;> rfl

theorem Value_asVal (h : Value s v) : asVal v = v := by
  obtain ⟨_,rfl⟩ := h.raw
  rfl

theorem asVal_clean {v} (h : (asVal v).ok = true) : v.ok = true := by
  cases v <;> first | exact h | simp [T.ok]

theorem singleton {x y : T} (h : [x] = [y]) : x = y := (List.cons.inj h).1

theorem pair_args {x y x' y' : T} (h : [x,y] = [x',y']) : x = x' ∧ y = y' :=
  ⟨(List.cons.inj h).1,singleton (List.cons.inj h).2⟩

end JsProof.JSCert.Typed.Invariant.Window
