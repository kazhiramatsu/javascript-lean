import JHeapInvariant

/-!
Representation invariants at the boundaries of the five ES5 judgments.
All observations use the concrete store. A clean tree alone can still
contain an unallocated object, an invalid UTF-16 unit or a stale scope.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

def Name (x : T) : Prop := ∃ u, x = units u ∧ Text.Representable u

/-- The underlying library also supports BigInt and symbols. Neither is
    a JSCert ES5 primitive. -/
inductive Primitive : T → Prop where
  | undef : Primitive undef
  | null : Primitive nullV
  | boolean (b : Bool) : Primitive (flag b)
  | number (n : Number) : Primitive (num n)
  | string (u : Text) : Text.Representable u → Primitive (units u)

inductive Value (s : T) : T → Prop where
  | primitive {x} : Primitive x → Value s x
  | object {i} : IsObj (getObj s (loc i)) → Value s (loc i)

inductive Reference (s : T) : T → Prop where
  | env {l k} (strict : Bool) : Bound (s.atN 1) l → Name k →
      Reference s (.node "ref" [.node "ref_base_type_env_loc" [l],k,flag strict])
  | property {v k} (strict : Bool) : Value s v → v ≠ nullV → Name k →
      Reference s (.node "ref" [.node "ref_base_type_value" [v],k,flag strict])

def Label (l : T) := l = emptyLab ∨ ∃ x, l = .node "label_string" [x] ∧ Name x

def Mutable (m : T) := m = atom "mutability_deletable" ∨
  m = atom "mutability_nondeletable" ∨ m = atom "mutability_immutable" ∨
  m = atom "mutability_uninitialized_immutable"

structure Bindings (s d : T) : Prop where
  list : d = ls d.args
  unique : UniqueKeys d
  cells : ∀ p ∈ d.args, ∃ k m v, p = pair k (pair m v) ∧ Name k ∧ Mutable m ∧ Value s v

inductive Environment (s : T) : T → Prop where
  | object {i} (b : Bool) : IsObj (getObj s (loc i)) → Environment s (envObj (loc i) (flag b))
  | declarative {d} : Bindings s d → Environment s (envDecl d)

/-- The outward search ends at the global environment. -/
structure Chain (s lex : T) : Prop where
  list : lex = ls lex.args
  unique : lex.args.Nodup
  last : lex.args.getLast? = some globalEnv
  live : ∀ k ∈ lex.args, Bound (s.atN 1) k

inductive Context (s : T) : T → Prop where
  | mk {lex variables receiver} (strict : Bool) :
      Chain s lex → Chain s variables → (∃ prior, lex.args = prior ++ variables.args) →
      Value s receiver → Context s (ctx lex variables receiver (flag strict))

inductive Ends (s : T) : T → Prop where
  | root {k} : slot (getObj s k) "object_proto_" = nullV → Ends s k
  | next {k i} : slot (getObj s k) "object_proto_" = loc i → Ends s (loc i) → Ends s k

structure ObjectAt (s k : T) : Prop where
  live : IsObj (getObj s k)
  keys : UniqueKeys ((getObj s k).atN 2)
  slots : Mapped ((getObj s k).atN 2)
  label : ∃ u, (getObj s k).atN 1 = units u
  chain : Ends s k
  scope : slot (getObj s k) "object_scope_" = absent ∨
    ∃ lex, slot (getObj s k) "object_scope_" = present lex ∧ Chain s lex

/-- Linked checks the raw graph, including own descriptors and every
    object-valued slot. Integer scope references are checked separately. -/
structure StateOK (s : T) : Prop where
  clean : s.ok = true
  allocation : ∃ n, Allocation s n
  linked : Linked s s
  global : getKey (s.atN 1) globalEnv = envObj (loc 21) no
  objects : ∀ k, Bound (s.atN 0) k → ObjectAt s k
  records : ∀ k, Bound (s.atN 1) k → Environment s (getKey (s.atN 1) k)

inductive Normal (s : T) : T → Prop where
  | empty : Normal s emptyRV
  | value {v} : Value s v → Normal s v
  | reference {r} : Reference s r → Normal s r

inductive Result (s : T) : T → Prop where
  | normal {v} : Normal s v → Result s (result "normal" v)
  | raised {v} : Value s v → Result s (result "throw" v)
  | returned {v} : Value s v → Result s (result "return" v)
  | stopped {v l} : (v = emptyRV ∨ Value s v) → Label l → Result s (result "break" v l)
  | continued {v l} : (v = emptyRV ∨ Value s v) → Label l → Result s (result "continue" v l)

inductive Outcome : T → Prop where
  | diverged : Outcome (atom "out_div")
  | terminated {s r} : StateOK s → Result s r → Outcome (.node "out_ter" [s,r])

/-- The eight instantiated reply sorts of the typed rules. Explicit
    undefined accessors are distinct from absent descriptor fields. -/
structure FieldsOK (s : T) (f : Objects.Properties.Fields) : Prop where
  valid : f.valid = true
  value : ∀ v, f.value = some v → Value s (.val v)
  getter : ∀ g, f.getter = some g → LiveAccessor s g
  setter : ∀ w, f.setter = some w → LiveAccessor s w

inductive Answer (s : T) : Ty → T → Prop where
  | value {v} : Value s v → Answer s .t_value v
  | reference {r} : Reference s r → Answer s .t_ref r
  | integer (z : Int) : Answer s .t_int (.z z)
  | string {x} : Name x → Answer s .t_string x
  | descriptor {f} : FieldsOK s f → Answer s .t_descriptor (.fields f)
  | missing : Answer s .t_full_descriptor (atom "full_descriptor_undef")
  | own {d} : LiveDescriptor s d → Answer s .t_full_descriptor (.attr d)
  | pair {a b} : Value s a → Value s b → Answer s (.pair .t_value .t_value) (pair a b)
  | list {xs} : (∀ x ∈ xs, Value s x) → Answer s (.seq .t_value) (ls xs)

inductive Reply (a : Ty) : T → Prop where
  | returned {s v} : StateOK s → Answer s a v → Reply a (.node "specret_val" [s,v])
  | abrupt {o} : Outcome o → (o = atom "out_div" ∨ (o.atN 1).atN 0 ≠ atom "restype_normal") →
      Reply a (.node "specret_out" [o])

/-- Later continuations can still use values, lexical bindings and
    callable accessors saved before effects. Existing payloads may change. -/
structure Later (s t : T) : Prop where
  object : ∀ i, IsObj (getObj s (loc i)) → IsObj (getObj t (loc i))
  environment : ∀ k, Bound (s.atN 1) k → Bound (t.atN 1) k
  accessor : ∀ i, LiveAccessor s (some i) → LiveAccessor t (some i)

def Advances (s o : T) := o = atom "out_div" ∨ Later s (o.atN 0)

def ReplyAdvances (s o : T) :=
  if o.tag = "specret_out" then Advances s (o.atN 0) else Later s (o.atN 0)

def OutputOK : Judgment → Prop
  | .javascript _ o | .prog _ _ _ o | .stat _ _ _ o | .expr _ _ _ o =>
      o.val.ok = true ∧ Outcome o.val
  | @Judgment.spec a _ _ _ o => o.val.ok = true ∧ Reply a o.val

/-- Structural source language. A registered syntax constructor must
    match its arity and argument sorts. Contextual early errors are a
    separate obligation of the source parser. -/
def syntaxSort : Ty → Bool
  | .t_prog | .t_expr | .t_stat | .t_literal | .t_label | .t_element | .t_funcbody
  | .t_propname | .t_propbody | .t_switchbody | .t_switchclause | .t_unary_op
  | .t_binary_op => true
  | _ => false

mutual
  inductive Source : Ty → T → Prop where
    | node {a k ts xs} : syntaxSort a = true → Signature k ts a →
        route k ts.length = some (k,ts.length,"node") → Sources ts xs → Source a (.node k xs)
    | nil {a} : Source (.seq a) nilV
    | cons {a x xs} : Source a x → Source (.seq a) (ls xs) → Source (.seq a) (ls (x :: xs))
    | none {a} : Source (.opt a) absent
    | some {a x} : Source a x → Source (.opt a) (present x)
    | pair {a b x y} : Source a x → Source b y → Source (.pair a b) (pair x y)
    | text {x} : Name x → Source .t_string x
    | flag (b : Bool) : Source .t_bool (flag b)
    | number (n : Number) : Source .t_number (num n)
    | null : Source .t_literal (atom "literal_null")
    | boolLiteral (b : Bool) : Source .t_literal (.node "literal_bool" [flag b])
    | numberLiteral (n : Number) : Source .t_literal (.node "literal_number" [num n])
    | emptyLabel : Source .t_label emptyLab
    | name {x} : Name x → Source .t_propname (.node "propname_identifier" [x])
    | stringName {x} : Name x → Source .t_propname (.node "propname_string" [x])
    | numberName (n : Number) : Source .t_propname (.node "propname_number" [num n])
    | unary {k} : k ∈ prepost → Source .t_unary_op (atom k)
    | binary {k} : k ∈ maths ++ bitFns ++ shifts ++ ["lt","gt","le","ge","and","or"] →
        Source .t_binary_op (atom ("binary_op_" ++ k))
    | forIn {l x y body} : Source (.seq .t_label) l → Source .t_expr x →
        Source .t_expr y → Source .t_stat body → Source .t_stat (.node "stat_for_in" [l,x,y,body])
    | forInVar {l x y e body} : Source (.seq .t_label) l → Name x → Source (.opt .t_expr) y →
        Source .t_expr e → Source .t_stat body → Source .t_stat (.node "stat_for_in_var" [l,x,y,e,body])
  inductive Sources : List Ty → List T → Prop where
    | noArgs : Sources [] []
    | args {a ts x xs} : Source a x → Sources ts xs → Sources (a :: ts) (x :: xs)
end

/- Extended syntax can carry values, earlier completions or requests.
    The output of the current judgment is never inspected. -/
mutual
  inductive Code (s : T) : Ty → T → Prop where
    | source {a x} : Source a x → Code s a x
    | expr {x} : Source .t_expr x → Code s .t_ext_expr x
    | stat {x} : Source .t_stat x → Code s .t_ext_stat x
    | prog {x} : Source .t_prog x → Code s .t_ext_prog x
    | literal {v} : Primitive v → Code s .t_prim v
    | answer {a v} : Answer s a v → Code s a v
    | object {i} : IsObj (getObj s (loc i)) → Code s .t_object_loc (loc i)
    | pre {i} : i < capacity → IsObj (getObj s (loc i)) → Code s .t_prealloc (loc i)
    | environment {k} : Bound (s.atN 1) k → Code s .t_env_loc k
    | context {c} : Context s c → Code s .t_execution_ctx c
    | normal {v} : Normal s v → Code s .t_resvalue v
    | result {r} : Result s r → Code s .t_res r
    | reply {a o} : Reply a o → ReplyAdvances s o → Code s (.reply a) o
    | out {o} : Outcome o → Advances s o → Code s .t_out o
    | none {a} : Code s (.opt a) absent
    | some {a x} : Code s a x → Code s (.opt a) (present x)
    | pair {a b x y} : Code s a x → Code s b y → Code s (.pair a b) (pair x y)
    | nil {a} : Code s (.seq a) nilV
    | cons {a x xs} : Code s a x → Code s (.seq a) (ls xs) → Code s (.seq a) (ls (x :: xs))
    | node {a k ts xs} : Signature k ts a → route k ts.length = some (k,ts.length,"node") →
        Codes s ts xs → Code s a (.node k xs)
  inductive Codes (s : T) : List Ty → List T → Prop where
    | noArgs : Codes s [] []
    | args {a ts x xs} : Code s a x → Codes s ts xs → Codes s (a :: ts) (x :: xs)
end

structure At (s c : T) (a : Ty) (x : T) : Prop where
  state : StateOK s
  context : Context s c
  cleanContext : c.ok = true
  cleanCode : x.ok = true
  code : Code s a x

def InputOK : Judgment → Prop
  | .javascript p _ => p.val.ok = true ∧ Source .t_prog p.val
  | .prog s c p _ => At s.val c.val .t_ext_prog p.val
  | .stat s c p _ => At s.val c.val .t_ext_stat p.val
  | .expr s c p _ => At s.val c.val .t_ext_expr p.val
  | @Judgment.spec a s c p _ => At s.val c.val (.request a) p.val

end JsProof.JSCert.Typed.Invariant
