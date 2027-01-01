import FlowSyntax

/-! Static checks for every function and every branch, including code after
a transfer. An early lexical reference must have a reserved cell. Its runtime
access checks initialization instead of falling through to an outer name. -/
set_option backward.match.sparseCases false
namespace JsProof.Flow.Scope

def binding (name : String) := identifier name

private inductive Status where
  | function | pending | localVar

private abbrev Env := List (String × Status)

private def unique (seen : List String) : List String → Result Unit
  | [] => .ok ()
  | name :: names => do
    if !binding name then reject "flow-binding" ("invalid strict binding " ++ name)
    if seen.contains name then reject "flow-duplicate" ("duplicate binding " ++ name)
    unique (name :: seen) names

private def reference (name : String) (write : Bool) : Env → Result Unit
  | [] => if (immutableGlobal name).isSome || (!write && (ErrorKind.named name).isSome) then .ok ()
    else reject "flow-free" ("unresolved name " ++ name)
  | (x, status) :: env =>
    if name ≠ x then reference name write env
    else match status with
      | .pending => reject "flow-tdz" ("reference before initialization of " ++ name)
      | .function =>
        if write then reject "flow-write" ("assignment to module function " ++ name)
        else .ok ()
      | .localVar => .ok ()

private abbrev ClosureCheck := Env → List String → List Stmt → Result Unit

private def ordinaryEnv (env : Env) : Env :=
  env.filter (fun p => p.1 != "super." && p.1 != "super()")

private def methodEnv (env : Env) : Env := ("super.",.localVar) :: ordinaryEnv env

/-- A private name can be repeated only to form an accessor pair on
one side of a class. The finished pair reserves the whole name. -/
private def names (env : Env) (members : List (Bool × Expr × Expr)) : Result Env := do
  let mut seen : List (String × Bool × MethodKind) := []
  for (side,name,elem) in members do
    if let .privateName x := name then
      if x = "constructor" then reject "flow-private" "invalid private name #constructor"
      let kind := match elem with | .method k .. => k | _ => MethodKind.plain
      match seen.find? (fun entry => entry.1 == x) with
      | none => seen := (x,side,kind) :: seen
      | some (_,other,prev) =>
        let pair := match prev,kind with
          | .getter,.setter | .setter,.getter => true
          | _,_ => false
        if side != other || !pair then reject "flow-private" ("duplicate private name #" ++ x)
        seen := (x,side,.plain) :: seen
  return (seen.map fun p => ("#" ++ p.1,Status.localVar)) ++ env

mutual
  private def returns : Stmt → Bool
    | .ret .. => true
    | .block ss => inStatements ss
    | .branch _ a b | .handle a _ b | .cleanup a b => returns a || returns b
    | .loop _ b | .forLoop _ _ b => returns b
    | _ => false
  termination_by structural s => s

  private def inStatements : List Stmt → Bool
    | [] => false
    | s :: ss => returns s || inStatements ss
  termination_by structural ss => ss
end

private def expression (nested : ClosureCheck) (env : Env) : Nat → Expr → Result Unit
  | 0, _ => reject "flow-limit" "expression nesting limit"
  | n+1, e => do
    let visit := expression nested env n
    match e with
    | .lit _ | .self | .newTarget => return ()
    | .ident name => reference name false env
    | .fixed w =>
      if env.any (fun p => p.1 == w.base) then reference w.base false env
    | .privateGet base x | .privateIn x base =>
      reference ("#" ++ x) false env
      visit base
    | .privateName _ | .staticBlock .. => reject "flow-private" "misplaced class element"
    | .arrow params body _ => nested env params body
    | .superGet k =>
      if !(env.any fun p => p.1 == "super.") then
        reject "flow-super" "super property outside a method"
      visit k
    | .superCall args =>
      if !(env.any fun p => p.1 == "super()") then
        reject "flow-super" "super call outside a derived constructor"
      args.forM visit
    | .classDef inner parent ctor members _ =>
      let classEnv ← match inner with
        | none => pure env
        | some x => do
          if !binding x then reject "flow-binding" ("invalid class name " ++ x)
          pure ((x,Status.localVar) :: env)
      if let some base := parent then expression nested classEnv n base
      -- The heritage expression sees only the outer private environment.
      -- Keys and closures can refer to a name declared later in this class.
      let bodyEnv ← names classEnv members
      let method := methodEnv bodyEnv
      if let some (ps,stmts) := ctor then
        let bodyEnv := if parent.isSome then ("super()",Status.localVar) :: method else method
        nested bodyEnv ps stmts
      for (side,key,value) in members do
        -- A computed key uses the enclosing this environment. A field
        -- initializer or method body has its own super binding.
        match key with
        | .privateName _ => pure ()
        | _ => expression nested bodyEnv n key
        match value with
        | .staticBlock body =>
          if !side || inStatements body then reject "flow-static" "return in class static block"
          nested method [] body
        | _ => expression nested method n value
    | .function inner params body _ =>
      -- An ordinary nested function is a boundary. Arrows inherit the
      -- nearest method environment, including its lexical super binding.
      let env := ordinaryEnv env
      if let some x := inner then
        if !binding x then reject "flow-binding" ("invalid function expression name " ++ x)
        nested ((x,.localVar) :: env) params body
      else nested env params body
    | .method kind params body =>
      match kind with
      | .getter => if !params.isEmpty then reject "flow-getter" "getter takes no parameters"
      | .setter => if params.length != 1 then reject "flow-setter" "setter requires one parameter"
      | .plain => pure ()
      nested (methodEnv env) params body
    | .nextBinding name update => reference name true env; visit update
    | .delete (.ident _) | .delete (.lit (.primitive .undef)) =>
      reject "flow-delete" "cannot delete an unqualified name in a module"
    | .delete a =>
      if a.privateTarget then reject "flow-private" "private references cannot be deleted"
      visit a
    | .chain base links =>
      visit base
      for link in links do
        match link with
        | .get .. => pure ()
        | .index _ e => visit e
        | .privateGet _ x => reference ("#" ++ x) false env
        | .call _ args => args.forM visit
    | .typeOf a | .unary _ a | .get a _ => visit a
    | .binary _ a b | .comma a b | .hasKey a b | .instanceOf a b | .index a b => visit a; visit b
    | .choose test yes no => visit test; visit yes; visit no
    | .call fn args | .construct fn args => visit fn; args.forM visit
    | .objectCall _ args =>
      if env.any (fun p => p.1 == "Object") then reference "Object" false env
      args.forM visit
    | .proxy _ args =>
      if env.any (fun p => p.1 == "Proxy") then reference "Proxy" false env
      args.forM visit
    | .reflect _ args | .reflectApply args | .reflectConstruct args =>
      if env.any (fun p => p.1 == "Reflect") then reference "Reflect" false env
      args.forM visit
    | .conversionCall op args =>
      if env.any (fun p => p.1 == op.base) then reference op.base false env
      args.forM visit
    | .isArrayCall args =>
      if env.any (fun p => p.1 == "Array") then reference "Array" false env
      args.forM visit
    | .array items =>
      for item in items do
        if let some e := item then visit e
    | .record fields =>
      for (k, value) in fields do
        if let some name := k then visit name
        visit value
    | .update _ _ lhs =>
      match lhs with
      | .ident name => reference name true env
      | .get .. | .index .. | .superGet .. | .privateGet .. | .fixed _ => visit lhs
      | _ => reject "flow-write" "invalid update target"
    | .assign lhs rhs | .modify _ lhs rhs =>
      match lhs with
      | .ident name => reference name true env
      | .get .. | .index .. | .superGet .. | .privateGet .. | .fixed _ => visit lhs
      | _ => reject "flow-write" "invalid assignment target"
      visit rhs

private abbrev Visit := Env → Stmt → Result Unit

private def sequence (step : Visit) (env : Env) : List Stmt → Result Unit
  | [] => .ok ()
  | s :: ss => do
    step env s
    -- Both let and const are readable now. Assigning to an initialized
    -- const is valid syntax and can still throw TypeError at runtime.
    match s with
    | .declare _ name _ => sequence step ((name, .localVar) :: env) ss
    | _ => sequence step env ss

private def frame (step : Visit) (outer : Env) (params : List String)
    (body : List Stmt) : Result Unit := do
  let locals := body.filterMap fun s => match s with
    | .declare _ name _ => some (name, Status.pending)
    | .reserve _ name => some (name, Status.localVar)
    | _ => none
  unique [] (params ++ locals.map Prod.fst)
  let env := locals ++ params.map (·, Status.localVar) ++ outer
  sequence step env body

private def statement (budget : Nat) : Nat → Bool → Visit
  | 0, _, _, _ => reject "flow-limit" "statement nesting limit"
  | n+1, inLoop, env, stmt => do
    let visit := statement budget n inLoop
    let expr := expression (frame (statement budget n false)) env budget
    match stmt with
    | .skip => return ()
    | .reserve _ name => reference name false env
    | .initLexical name e => reference name true env; expr e
    | .expr e | .declare _ _ e | .ret e | .raise e => expr e
    | .block body => frame visit env [] body
    | .branch test yes no => expr test; visit env yes; visit env no
    | .loop test body => expr test; statement budget n true env body
    | .forLoop test update body => expr test; expr update; statement budget n true env body
    | .breakLoop | .nextLoop =>
      if !inLoop then reject "flow-loop" "break or continue outside a loop"
    | .handle body param handler =>
      visit env body
      let .block stmts := handler | reject "flow-catch" "expected a catch block"
      frame visit env param.toList stmts
    | .cleanup body after => visit env body; visit env after

/-- Module declarations are visible throughout the module. No host names
are supplied. The token count bounds syntax recursion, not execution. -/
def checkWith (imports : List String) (budget : Nat) (m : Module) : Result Unit := do
  let names := imports ++ m.map Decl.name
  unique [] names
  let env := names.map (·, Status.function)
  m.forM fun f => frame (statement budget budget false) env f.params f.body

def check := checkWith []

end JsProof.Flow.Scope
