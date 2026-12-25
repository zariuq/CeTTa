#!/usr/bin/env python3
"""Loads HOL Light's library with a kernel that writes down each inference that it performs.

    hol_light_record.py HOL_LIGHT INFERENCES [SCRIPT]

HOL_LIGHT is the directory of a built HOL Light, of which a copy is changed, and it has to run in this environment.
INFERENCES is the file to be written. hol_light_proofs.py makes of it the proofs of the theorems with names, and
tools/check_hol_light.metta checks these. With a SCRIPT only the kernel is loaded, and then the script, which names its
theorems with record_name. The small record in tests/hol_light/computed_kernel is that of the script small.ml there.

The kernel is HOL Light's own fusion.ml. A theorem gets a number, the place of its inference in the
file; no test of the kernel is touched. The replacements below are exact, so another version of
fusion.ml is refused rather than changed in a wrong place.

INFERENCES is a text, one item in a line. Types, terms and inferences are numbered from 0.

  a NAME            a type variable              b ID.. | NAME    the type NAME of these types
  v TYPE NAME       a variable                   c TYPE NAME      a constant
  e F X             F applied to X               f V BODY         an abstraction
  y ARITY NAME      a new type                   k TYPE NAME      a new constant
  R T  B T  U T     REFL, BETA, ASSUME           F V H            ABS
  V H H  E H H  P H H  Z H H                     TRANS, MK_COMB, EQ_MP, DEDUCT_ANTISYM_RULE
  S H OLD NEW ..    INST                         T H OLD NEW ..   INST_TYPE
  X T               an axiom                     C T NAME         NAME is defined as T
  A H TYPE ABS REP  the first theorem of a type definition, D its second
  M FILE            the next inferences belong to FILE
  N H T.. | NAME    the theorem H is called NAME; its hypotheses and its conclusion are T.."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

DECLARATIONS = '''  type thm = Sequent of (term list * term * int)

  let record = open_out (Sys.getenv "HOL_RECORD")
  let performed = ref 0
  let type_numbers : (string * int list, int) Hashtbl.t = Hashtbl.create 1000
  let name_numbers : (string, int) Hashtbl.t = Hashtbl.create 1000
  let term_numbers : (int * int * int, int) Hashtbl.t = Hashtbl.create 1000000
  let name_number s =
    try Hashtbl.find name_numbers s with Not_found ->
      let n = Hashtbl.length name_numbers in Hashtbl.add name_numbers s n; n
  let rec type_number ty =
    let key = match ty with
        Tyvar s -> (s, [-1])
      | Tyapp(s,l) -> (s, List.map type_number l) in
    try Hashtbl.find type_numbers key with Not_found ->
      let n = Hashtbl.length type_numbers in
      Hashtbl.add type_numbers key n;
      (match ty with
         Tyvar s -> Printf.fprintf record "a %s\\n" s
       | Tyapp(s,_) ->
           output_string record "b";
           List.iter (fun i -> Printf.fprintf record " %d" i) (snd key);
           Printf.fprintf record " | %s\\n" s);
      n
  let numbered key write =
    try Hashtbl.find term_numbers key with Not_found ->
      let n = Hashtbl.length term_numbers in
      Hashtbl.add term_numbers key n; write (); n
  let rec term_number tm =
    match tm with
      Var(s,ty) -> let i = type_number ty in
        numbered (0,name_number s,i) (fun () -> Printf.fprintf record "v %d %s\\n" i s)
    | Const(s,ty) -> let i = type_number ty in
        numbered (1,name_number s,i) (fun () -> Printf.fprintf record "c %d %s\\n" i s)
    | Comb(f,x) -> let i = term_number f in let j = term_number x in
        numbered (2,i,j) (fun () -> Printf.fprintf record "e %d %d\\n" i j)
    | Abs(v,b) -> let i = term_number v in let j = term_number b in
        numbered (3,i,j) (fun () -> Printf.fprintf record "f %d %d\\n" i j)
  let performing () = let n = !performed in performed := n + 1; n
  let of_term tag tm =
    let i = term_number tm in Printf.fprintf record "%s %d\\n" tag i; performing ()
  let of_theorems tag p q = Printf.fprintf record "%s %d %d\\n" tag p q; performing ()
  let record_mark s = Printf.fprintf record "M %s\\n" s
'''

INTERFACE = '''type thm

      val record_mark : string -> unit
      val record_name : string -> thm -> unit
      val record_close : unit -> unit
'''

KERNEL = [
    ('      type thm\n', '      ' + INTERFACE),
    ('  type thm = Sequent of (term list * term)\n', DECLARATIONS),
    ('    else the_type_constants := (name,arity)::(!the_type_constants)',
     '    else (Printf.fprintf record "y %d %s\\n" arity name;\n'
     '          the_type_constants := (name,arity)::(!the_type_constants))'),
    ('    else the_term_constants := (name,ty)::(!the_term_constants)',
     '    else (let i = type_number ty in Printf.fprintf record "k %d %s\\n" i name;\n'
     '          the_term_constants := (name,ty)::(!the_term_constants))'),
    ('''  let dest_thm (Sequent(asl,c)) = (asl,c)

  let hyp (Sequent(asl,c)) = asl

  let concl (Sequent(asl,c)) = c
''', '''  let dest_thm (Sequent(asl,c,_)) = (asl,c)

  let hyp (Sequent(asl,c,_)) = asl

  let concl (Sequent(asl,c,_)) = c

  let record_name name (Sequent(asl,c,p)) =
    let ids = List.map term_number asl in let i = term_number c in
    Printf.fprintf record "N %d" p;
    List.iter (fun i -> Printf.fprintf record " %d" i) (ids @ [i]);
    Printf.fprintf record " | %s\\n" name

  let record_close () = close_out record
'''),
    ('    Sequent([],safe_mk_eq tm tm)\n',
     '    let c = safe_mk_eq tm tm in Sequent([],c,of_term "R" tm)\n'),
    ('  let TRANS (Sequent(asl1,c1)) (Sequent(asl2,c2)) =',
     '  let TRANS (Sequent(asl1,c1,p1)) (Sequent(asl2,c2,p2)) ='),
    ('        when alphaorder m1 m2 = 0 -> Sequent(term_union asl1 asl2,Comb(eql,r))',
     '        when alphaorder m1 m2 = 0 ->\n'
     '          Sequent(term_union asl1 asl2,Comb(eql,r),of_theorems "V" p1 p2)'),
    ('  let MK_COMB(Sequent(asl1,c1),Sequent(asl2,c2)) =',
     '  let MK_COMB(Sequent(asl1,c1,p1),Sequent(asl2,c2,p2)) ='),
    ('''             -> Sequent(term_union asl1 asl2,
                        safe_mk_eq (Comb(l1,l2)) (Comb(r1,r2)))''',
     '''             -> let c = safe_mk_eq (Comb(l1,l2)) (Comb(r1,r2)) in
                Sequent(term_union asl1 asl2,c,of_theorems "E" p1 p2)'''),
    ('  let ABS v (Sequent(asl,c)) =', '  let ABS v (Sequent(asl,c,p)) ='),
    ('         -> Sequent(asl,safe_mk_eq (Abs(v,l)) (Abs(v,r)))',
     '''         -> let c' = safe_mk_eq (Abs(v,l)) (Abs(v,r)) in
            Sequent(asl,c',of_theorems "F" (term_number v) p)'''),
    ('        -> Sequent([],safe_mk_eq tm bod)',
     '        -> let c = safe_mk_eq tm bod in Sequent([],c,of_term "B" tm)'),
    ('then Sequent([tm],tm)', 'then Sequent([tm],tm,of_term "U" tm)'),
    ('  let EQ_MP (Sequent(asl1,eq)) (Sequent(asl2,c)) =',
     '  let EQ_MP (Sequent(asl1,eq,p1)) (Sequent(asl2,c,p2)) ='),
    ('        -> Sequent(term_union asl1 asl2,r)',
     '        -> Sequent(term_union asl1 asl2,r,of_theorems "P" p1 p2)'),
    ('  let DEDUCT_ANTISYM_RULE (Sequent(asl1,c1)) (Sequent(asl2,c2)) =',
     '  let DEDUCT_ANTISYM_RULE (Sequent(asl1,c1,p1)) (Sequent(asl2,c2,p2)) ='),
    ("    Sequent(term_union asl1' asl2',safe_mk_eq c1 c2)",
     '''    let c = safe_mk_eq c1 c2 in
    Sequent(term_union asl1' asl2',c,of_theorems "Z" p1 p2)'''),
    ('''  let INST_TYPE theta (Sequent(asl,c)) =
    let inst_fn = inst theta in
    Sequent(term_image inst_fn asl,inst_fn c)''',
     '''  let written tag p number theta =
    let pairs = List.map (fun (t,x) -> let i = number x in let j = number t in (i,j)) theta in
    Printf.fprintf record "%s %d" tag p;
    List.iter (fun (i,j) -> Printf.fprintf record " %d %d" i j) pairs;
    output_string record "\\n"; performing ()

  let INST_TYPE theta (Sequent(asl,c,p)) =
    let inst_fn = inst theta in
    let asl' = term_image inst_fn asl in let c' = inst_fn c in
    Sequent(asl',c',written "T" p type_number theta)'''),
    ('''  let INST theta (Sequent(asl,c)) =
    let inst_fun = vsubst theta in
    Sequent(term_image inst_fun asl,inst_fun c)''',
     '''  let INST theta (Sequent(asl,c,p)) =
    let inst_fun = vsubst theta in
    let asl' = term_image inst_fun asl in let c' = inst_fun c in
    Sequent(asl',c',written "S" p term_number theta)'''),
    ('''      let th = Sequent([],tm) in
       (the_axioms''', '''      let th = Sequent([],tm,of_term "X" tm) in
       (the_axioms'''),
    ('             let dth = Sequent([],safe_mk_eq c r) in',
     '''             let dc = safe_mk_eq c r in
             let i = term_number r in
             let n = (Printf.fprintf record "C %d %s\\n" i cname; performing ()) in
             let dth = Sequent([],dc,n) in'''),
    ('  let new_basic_type_definition tyname (absname,repname) (Sequent(asl,c)) =',
     '  let new_basic_type_definition tyname (absname,repname) (Sequent(asl,c,p)) ='),
    ('''    Sequent([],safe_mk_eq (Comb(abs,mk_comb(rep,a))) a),
    Sequent([],safe_mk_eq (Comb(P,r))
                          (safe_mk_eq (mk_comb(rep,mk_comb(abs,r))) r))''',
     '''    let c1 = safe_mk_eq (Comb(abs,mk_comb(rep,a))) a in
    let c2 = safe_mk_eq (Comb(P,r))
                          (safe_mk_eq (mk_comb(rep,mk_comb(abs,r))) r) in
    Printf.fprintf record "A %d %s %s %s\\n" p tyname absname repname;
    let i = performing () in
    output_string record "D\\n";
    let j = performing () in
    Sequent([],c1,i), Sequent([],c2,j)'''),
]

# HOL Light's own list of theorems is written by hand. Its program update_database.ml asks OCaml for
# every value of type thm at the top level, so that no named theorem is forgotten.
NAMES = '''record_mark "the names";;
let theorems = ref ([]:(string*thm)list);;
#use "update_database.ml";;
do_list (fun (name,th) -> record_name name th) !theorems;;
'''
END = '''record_close();;
print_endline "RECORDED";;
exit 0;;
'''


def replaced(text, changes, source):
    for old, new in changes:
        if text.count(old) != 1:
            raise SystemExit(f"{source}: another version, this text occurs {text.count(old)} times:\n{old}")
        text = text.replace(old, new)
    return text


def prepare(hol_light, folder, script):
    """Copies the sources of a built HOL Light, with the kernel that records."""
    for pattern in ("*.ml", "*.cmi", "*.cmo", "ocaml-hol"):
        for source in hol_light.glob(pattern): shutil.copy2(source, folder)
    kernel, loader, start = folder / "fusion.ml", folder / "hol_lib.ml", folder / "hol.ml"
    kernel.write_text(replaced(kernel.read_text(), KERNEL, kernel))
    before, load, after = loader.read_text().partition('loads "fusion.ml";;\n')
    files = [] if script else re.findall(r'^loads "([^"]+)";;', after, re.M)
    loader.write_text(before + load + "".join(f'record_mark "{f}";;\nloads "{f}";;\n' for f in files))
    if script: shutil.copy2(script, folder / "recorded_script.ml")
    start.write_text(start.read_text().partition('loads "help.ml";;')[0] + ('#use "recorded_script.ml";;\n' if script else NAMES) + END)


def record(hol_light, target, script=None):
    with tempfile.TemporaryDirectory() as folder:
        prepare(hol_light, Path(folder), script)
        environment = {**os.environ, "HOLLIGHT_DIR": folder, "HOLLIGHT_USE_MODULE": "0", "HOL_RECORD": str(target.absolute())}
        with open(Path(folder) / "log", "w+", errors="replace") as log:
            subprocess.run([Path(folder) / "ocaml-hol", "-init", "hol.ml", "-I", folder], cwd=folder, env=environment,
                           stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
            log.seek(0)
            said = log.read()
    if "\nRECORDED\n" not in said: sys.exit(f"HOL Light stopped before the end:\n{said[-2000:]}")


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4): sys.exit(__doc__)
    record(*map(Path, sys.argv[1:]))
