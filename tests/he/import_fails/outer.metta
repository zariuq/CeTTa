!(import! &self inner)
!(println! "the outer module is being loaded")
!(import! &self no_such_module)
