import JControl
import JInitial
namespace JsProof.JSCert.Concrete
set_option maxHeartbeats 5000000

def collectVars : T → List T
  | .node k xs =>
    let vs := xs.flatMap collectVars
    let names := fun (x : T) => x.args.map (·.atN 0)
    match k,xs with
    | "stat_var_decl",[l] => names l
    | "stat_for_var",[_ ,l,_,_,_] => names l ++ vs
    | "stat_for_in_var",[_,x,_,_,_] => x :: vs
    | "element_func_decl",_ | "funcbody_intro",_ => []
    | _,_ => vs
  | _ => []

def annotate (strict : T) (labs : List T) : T → T
  | .node k xs =>
    let b := if k == "prog_intro" && xs.head? == some yes then yes else strict
    let more := if k == "stat_label" then T.node "label_string" [xs.headD absent] :: labs else []
    let ys := xs.map (annotate b more)
    if k == "expr_object" then .node k xs else
    if k == "prog_intro" then .node k (ys.set 0 b) else
    if ["stat_while","stat_do_while","stat_for","stat_for_var","stat_for_in","stat_for_in_var","stat_switch"].contains k then
      .node k (ys.set 0 (ls (emptyLab :: (if k == "stat_switch" then (xs.headD nilV).args else labs))))
    else .node k ys
  | x => x

structure Input where
  parses : List (T × T × Option T) := []

def program (b : T) (es : List T) := T.node "prog_intro" [b,ls es]
def oneExpr (b e : T) := program b [.node "element_stat" [.node "stat_expr" [e]]]
def parseEntry (cfg : Input) (s b : T) : Option (Option T) := do
  if let some (_,_,p) := cfg.parses.find? (fun (x,y,_) => x == s && y == b) then return p
  if s == text "" then return some (program b [])
  if s == text "null" then return some (oneExpr b (.node "expr_literal" [atom "literal_null"]))
  if s == text "true" || s == text "false" then
    return some (oneExpr b (.node "expr_literal" [.node "literal_bool" [flag (s == text "true")]]))
  let .val (.primitive (.text u)) := s | none
  guard (!u.isEmpty && u.all (fun c => 48 ≤ c && c ≤ 57) && (u.length == 1 || u.head? != some 48))
  return some (oneExpr b (.node "expr_literal" [.node "literal_number" [num (fromText u)]]))

def syntaxOps (cfg : Input) : String → List T → Option T
  | "state_initial", [] => some initial
  | "execution_ctx_initial", [b] => some (ctx rootLex rootLex (pre "prealloc_global") b)
  | "prealloc_native_error", [e] => some (pre ("prealloc_" ++ e.tag))
  | "prealloc_native_error_proto", [e] => some (pre ("prealloc_native_error_proto_" ++ (e.tag.drop 13).toString))
  | "parse", [s,b,p] => some (flag (parseEntry cfg s b == some (some p)))
  | "add_infos_prog", [b,p] => some (annotate b [] p)
  | "prog_intro_strictness", [p] => some (p.atN 0)
  | "prog_vardecl", [p] => some (ls (collectVars p))
  | "prog_funcdecl", [p] => some (ls ((p.atN 1).args.filterMap fun e =>
    if e.tag == "element_func_decl" then some (.node "funcdecl_intro" e.args) else none))
  | "funcdecl_name", [f] => some (f.atN 0)
  | "funcdecl_parameters", [f] => some (f.atN 1)
  | "funcdecl_body", [f] => some (f.atN 2)
  | "funcbody_prog", [f] => some (f.atN 0)
  | "funcbody_is_strict", [f] => some ((f.atN 0).atN 0)
  | "funcbody_empty", [f] => some (flag ((f.atN 0).atN 1 == nilV))
  | "convert_literal_to_prim", [l] => some (if l.tag == "literal_null" then nullV else asVal (l.atN 0))
  | "string_of_propname", [p] => match p.atN 0 with
    | .val (.primitive d) => some (toStr d)
    | _ => none
  | "is_syntactic_eval", [e] => some (flag (e == .node "expr_identifier" [text "eval"]))
  | _,_ => none
end JsProof.JSCert.Concrete
