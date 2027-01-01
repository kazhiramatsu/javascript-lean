import re,collections
def signatures(clean):
 sig={}
 for file in ['JsSyntax.v','JsPrettyInterm.v']:
  data='\n'.join(clean(file))
  for m in re.finditer(r"^\s*\|\s*([\w']+)\s*:\s*([^|.=]+?)(?=\s*(?:\||\.|\n\s*(?:with|Inductive|Definition|Record) ))",data,re.M):
   items=[];cur='';nest=0
   for part in re.split('(->)',m[2].strip()):
    if part=='->' and nest==0:items.append(' '.join(cur.split()));cur='';continue
    cur+=part;nest+=part.count('(')-part.count(')')
   sig[m[1]]=items+[' '.join(cur.split())]
 return sig
def infer(z,sig,vs,acc):
 if len(z)>0 and isinstance(z[0],str) and z[0] in sig and len(z)==len(sig[z[0]]):
  for x,t in zip(z[1:],sig[z[0]]):
   if isinstance(x,str) and x in vs:acc[x].add(t)
 for e in z:
  if isinstance(e,list):infer(e,sig,vs,acc)
fallback={'extp':'ext_prog','extt':'ext_stat','exte':'ext_expr','exts':'ext_spec','lex':'lexical_env',"lex'":'lexical_env','oldlex':'lexical_env','lextail':'lexical_env','Ls':'lexical_env','Elision':'list (option expr)','oes':'list (option expr)','lenuint32':'int','pn':'propname','vs':'list value','number_op':'(number -> number)','is_pre':'bool','b_unsigned':'bool','vsetter':'value','B':'call','index':'int','v_old':'value','mu':'mutability','xbd':'string','vthrower':'value','bd':'funcbody','vproto':'value','sclass':'string','array':'object_loc','boundArgs':'list value','ilen':'int','next':'string','T':'Type','lv':'object_loc','class':'class_name','vlen':'value','slen':'string','nlen':'number','bdefined':'bool','vfunc':'value','smsg':'string','sname':'string','velem':'value','vindx':'string','prop':'prop_name','sindex':'prop_name','largs':'object_loc','lproto':'object_loc','lf':'object_loc','target':'object_loc','lmap':'object_loc','lgetter':'object_loc','lsetter':'object_loc','lthis':'object_loc','vd':'string','pds':'propdefs','sep':'string'}
def pick(x,cs,k):
 if x=='ext':return '(value -> ext_spec)' if k=='red_expr_shift_op' else 'ext_expr'
 if x=='co' and k.startswith('red_stat_'):return 'option (string * stat)'
 if x=='fo' and k.startswith('red_spec_binding_'):return 'object_loc'
 if x in fallback and (len(cs)!=1 or cs=={'res'}):return fallback[x]
 if len(cs)==1:return next(iter(cs))
 raise ValueError((x,cs,k))
