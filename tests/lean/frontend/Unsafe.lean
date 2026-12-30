set_option Elab.async false

unsafe def before (x : Nat) := x + 1
theorem between : True := True.intro
unsafe def after (x : Nat) := before x + 1
